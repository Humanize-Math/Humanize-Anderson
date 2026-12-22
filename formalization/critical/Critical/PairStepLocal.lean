import Critical.PairStepClock

/-! Continuation on a partial interval, followed by the terminal singleton. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairStepLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem MeanUpTo.through {i j : ℕ} {x y : ℝ} (h : MeanUpTo a P j y K e)
    (hi : i ≤ j) (hx : x ∈ a.r.arc i) (hxy : x ≤ y) :
    MeanBound a P i x (coupling a.i.strength a.i.ε) ∧ PeelPoints a P i x e.f e.z K e.c := by
  rcases hi.eq_or_lt with rfl|hi
  · exact h.present x hx hxy
  · exact h.past i hi x hx

theorem MeanUpTo.advance (ho : b.p.Origin W φ L B)
    {y : ℝ} (hh : MeanUpTo b.p P b.j y K e) :
    (full b).Peel e.f e.z K e.c y := by
  intro i hi x hx hxy
  have hf := (hh.through hi (scan_arc hi hx) hxy).2
  rw [PeelPoints,track_field (full b) ho hi hx] at hf
  exact hf

theorem local_pair_before (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : TailRange), e.z ≤ 1 → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
        AdmissibleRecord W φ q m L B J a → ∀ j < a.r.k, ∀ t ∈ a.r.arc j,
        priorSafe a P j → MeanUpTo a P j t K e →
        loadAt μ₀ (courseField a j t) 2 t ≤ C*(coupling a.i.strength a.i.ε)^2 := by
  obtain ⟨C,hC,hs⟩ := start_pair_bound W φ m L J hm hb
  refine ⟨pairBudget β C,add_nonneg (le_max_of_le_left hC) (by norm_num),?_⟩
  intro e hu
  let S : Course (Space Ω) m → Prop := fun _ => True
  obtain ⟨K,hK,h₁⟩ := prior_scalar W φ m L J hu hm hmv hb S
  obtain ⟨M,_,h₂⟩ := Track.advance_costs W φ m (L+1) B hm e.strength e.top hu e.rate
  refine ⟨max K M,lt_max_of_lt_left hK,?_⟩
  filter_upwards [hs,h₁,h₂,pair_tail_cost q.setup.loss.pos.le,eventually_ge_atTop (2:ℝ)]
    with N he h₁ h₂ h₃ hn
  intro a ha hr j hj t ht hp hl
  subst N
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  have hm' := MeanUpTo.advance (b := b) hr.origin (hl.mono (le_max_right K M))
  have hk := h₂ (full b) hr.origin rfl t (full_arc (b := b) le_rfl ht).1 hm'
  exact reach_cases (b := b) hr.origin hr.corridor hn ht hk
    (h₃ hr.corridor) (he (b := b) hr rfl) (h₁ b rfl ⟨hr,(hl.mono (le_max_left K M)).past⟩)

theorem local_pair (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : TailRange), e.z ≤ 1 → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
        AdmissibleRecord W φ q m L B J a → ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j,
        priorSafe a P j → MeanUpTo a P j t K e →
        loadAt μ₀ (courseField a j t) 2 t ≤ C*(coupling a.i.strength a.i.ε)^2 := by
  obtain ⟨C,hC,hs⟩ := local_pair_before W φ m L J hm hmv hb
  refine ⟨C+1,by positivity,?_⟩
  intro e hu
  obtain ⟨K,hK,hs'⟩ := hs e hu
  refine ⟨K,hK,?_⟩
  filter_upwards [hs',post_pair_cost W φ m (L+1) B hm] with N h₁ h₂
  intro a ha hr j hj t ht hp hl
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
    have he := h₁ a ha hr i hi' t hx
      (fun j hj => hp j (hj.trans hi')) (hl.earlier hi')
    rw [add_mul,one_mul]
    exact hf.trans (add_le_add he (ha ▸ inv_le_pair hr.corridor))
  · exact (h₁ a ha hr j hj t ht hp hl).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

theorem pair_step (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (rates : Contact.Rates) (e : TailRange), D ≤ rates.L →
      e.z ≤ 1 → PairStep W φ m L B J rates e := by
  obtain ⟨C,hC,hs⟩ := local_pair W φ m L J hm hmv hb
  refine ⟨2*C,by positivity,?_⟩
  intro rates e hD hu
  obtain ⟨K,hK,hs'⟩ := hs e hu
  refine ⟨K,hK,?_⟩
  filter_upwards [hs'] with N hh
  intro a ha hr g A j hj t ht _ hp hl
  refine (hh a ha hr j hj t ht hp hl).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg g)]

end Critical.Shield.Method
