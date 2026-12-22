import Critical.PairPostRates
import Critical.PairPrefixSwitch

/-! All faces, including the final post-insertion face. The order-two
assumption is discharged before the first-contact test is run. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairPostCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}

local notation "μ₀" => (law P : Measure (Space Ω))
open OffBall.Source

theorem AdmissibleRecord.steps (ha : AdmissibleRecord W φ q m L B J a) :
    0 < a.r.k := by
  obtain ⟨N,p,r,h,_,_,_,_,_,_,rfl⟩ := ha
  have hh := prior_index W φ q p r h (r.onArc (le_refl r.k) (r.arc_left r.k))
  exact lt_of_le_of_lt (Nat.zero_le _) hh

theorem post_pair_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      a.Origin W φ L B → ∀ j < a.r.k, priorSafe a P (j+1) →
      let X := a.r.logPoint (j+1)
      loadAt μ₀ (courseField a (j+1) X) 2 X ≤
        loadAt μ₀ (courseField a j X) 2 X + N⁻¹ := by
  filter_upwards [outgoing_charge W φ m L B hm] with N hn
  intro a ha ho j hj hp X
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i (hi.trans (Nat.lt_succ_self _))).safe⟩
  have he : X = OffBall.Source.decision b := by
    unfold X
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  rw [he]
  exact hn (v := b) ho ha (hp j (Nat.lt_succ_self _)).safe

def PairControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J C : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, nearCap a P A g j t → priorSafe a P j →
      loadAt μ₀ (courseField a j t) 2 t ≤ C*g^2

theorem pair_control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (rates : Contact.Rates) (e : TailRange), e.z ≤ 1 →
      MeanControl W φ q m L B J rates e → PairControl W φ m L B J C rates := by
  obtain ⟨C,hC,hs⟩ := pair_before W φ m L J hm hmv hb
  refine ⟨C+1,by positivity,?_⟩
  intro rates e hu h
  filter_upwards [hs rates e hu h,post_pair_cost W φ m (L+1) B hm] with N h₁ h₂
  intro a ha hr g A j hj t ht hc hp
  rcases hj.eq_or_lt with hj|hj
  · subst j
    rw [a.r.last_arc,Set.mem_singleton_iff] at ht
    let i := a.r.k - 1
    have hi : i+1 = a.r.k := Nat.sub_add_cancel hr.steps
    have hi' : i < a.r.k := hi.le
    have ht' : t = a.r.logPoint (i+1) := by rw [hi]; exact ht
    have hf := h₂ a ha hr.origin i hi' (by rw [hi]; exact hp)
    dsimp only at hf
    rw [← ht',hi] at hf
    have hx : t ∈ a.r.arc i := ht'.symm ▸ a.r.arc_right i
    have he := h₁ a ha hr i hi' t hx (hc.restrict_earlier hi'.le hx le_rfl)
      (fun j hj => hp j (hj.trans hi'))
    rw [add_mul,one_mul]
    exact hf.trans (add_le_add he (ha ▸ inv_le_pair hr.corridor))
  · exact (h₁ a ha hr j hj t ht hc hp).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

theorem peel_of_mean (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (rates : Contact.Rates) (e : TailRange), D ≤ rates.L →
      e.z ≤ 1 → MeanControl W φ q m L B J rates e → PeelControl W φ q m L B J rates e := by
  obtain ⟨C,hC,hs⟩ := pair_control W φ m L J hm hmv hb
  refine ⟨2*C,by positivity,?_⟩
  intro rates e hD hu h K hK
  filter_upwards [h K hK,hs rates e hu h] with N h₁ h₂
  intro a ha hr g A j hj t ht hc hp
  obtain ⟨hf,he⟩ := h₁ a ha hr j hj t ht hc hp
  refine ⟨⟨hf.first,?_⟩,he⟩
  refine (h₂ a ha hr j hj t ht hc hp).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg g)]

end Critical.Shield.Method
