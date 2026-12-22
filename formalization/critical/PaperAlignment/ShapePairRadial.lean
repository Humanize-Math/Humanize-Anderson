import Critical.RadialPair
import PaperAlignment.ShapeCellControl
import PaperAlignment.ShapePairPrior
import PaperAlignment.ShapePairSeed
import PaperAlignment.ShapePairSlots
import PaperAlignment.ShapePairCharge

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass NNReal InnerProductSpace
local instance segBetweenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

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


theorem segment_uniform_local_pair_before (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (hMass : SegmentMass W φ χ m L B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℝ) (e : TailRange), e.z ≤ 1 → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
        AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a → ∀ j < a.r.k, ∀ t ∈ a.r.arc j,
        priorSafe a P j → MeanUpTo a P j t K e →
        loadAt μ₀ (courseField a j t) 2 t ≤ C*(coupling a.i.strength a.i.ε)^2 := by
  obtain ⟨C,hC,hs⟩ := segment_uniform_start_pair W φ χ m L hm hb
  refine ⟨pairBudget β C,add_nonneg (le_max_of_le_left hC) (by norm_num),?_⟩
  intro J e hu
  let S : Course (Space Ω) m → Prop := fun _ => True
  obtain ⟨K,hK,h₁⟩ := segment_prior_scalar W φ χ m L J hu hm hmv hb hMass S
  obtain ⟨M,_,h₂⟩ := Track.segment_advance_costs W φ χ m (L+1) B hm e.strength e.top hu e.rate
  refine ⟨max K M,lt_max_of_lt_left hK,?_⟩
  filter_upwards [hs J,h₁,h₂,pair_tail_cost q.setup.loss.pos.le,eventually_ge_atTop (2:ℝ)]
    with N he h₁ h₂ h₃ hn
  intro t₀ ht₀ a ha hr j hj t ht hp hl
  subst N
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  have hm' := MeanUpTo.advance (b := b) hr.origin (hl.mono (le_max_right K M))
  have hk := h₂ ht₀ (full b) hr.origin rfl t (full_arc (b := b) le_rfl ht).1 hm'
  exact reach_cases (b := b) hr.origin hr.corridor hn ht hk
    (h₃ hr.corridor) (he ht₀ (b := b) hr rfl) (h₁ ht₀ b rfl ⟨hr,(hl.mono (le_max_left K M)).past⟩)

theorem segment_uniform_local_pair (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (hMass : SegmentMass W φ χ m L B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℝ) (e : TailRange), e.z ≤ 1 → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
        AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a → ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j,
        priorSafe a P j → MeanUpTo a P j t K e →
        loadAt μ₀ (courseField a j t) 2 t ≤ C*(coupling a.i.strength a.i.ε)^2 := by
  obtain ⟨C,hC,hs⟩ := segment_uniform_local_pair_before W φ χ m L hm hmv hb hMass
  refine ⟨C+1,by positivity,?_⟩
  intro J e hu
  obtain ⟨K,hK,hs'⟩ := hs J e hu
  refine ⟨K,hK,?_⟩
  filter_upwards [hs',segment_post_pair_cost W φ χ m (L+1) B hm] with N h₁ h₂
  intro t₀ ht₀ a ha hr j hj t ht hp hl
  rcases hj.eq_or_lt with hj|hj
  · subst j
    rw [a.r.last_arc,Set.mem_singleton_iff] at ht
    let i := a.r.k - 1
    have hi : i+1 = a.r.k := Nat.sub_add_cancel hr.steps
    have hi' : i < a.r.k := hi.le
    have ht' : t = a.r.logPoint (i+1) := by rw [hi]; exact ht
    have hf := h₂ ht₀ a ha hr.origin i hi' (by rw [hi]; exact hp)
    dsimp only at hf
    rw [← ht',hi] at hf
    have hx : t ∈ a.r.arc i := ht'.symm ▸ a.r.arc_right i
    have he := h₁ ht₀ a ha hr i hi' t hx
      (fun j hj => hp j (hj.trans hi')) (hl.earlier hi')
    rw [add_mul,one_mul]
    exact hf.trans (add_le_add he (ha ▸ inv_le_pair hr.corridor))
  · exact (h₁ ht₀ a ha hr j hj t ht hp hl).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

theorem segment_uniform_pair_step (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (hMass : SegmentMass W φ χ m L B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (J κ : ℝ) (rates : Contact.Rates) (e : TailRange), D ≤ rates.L →
      e.z ≤ 1 → SegmentPairStep W φ χ m L B J κ rates e := by
  obtain ⟨C,hC,hs⟩ := segment_uniform_local_pair W φ χ m L hm hmv hb hMass
  refine ⟨2*C,by positivity,?_⟩
  intro J κ rates e hD hu
  obtain ⟨K,hK,hs'⟩ := hs J e hu
  refine ⟨K,hK,?_⟩
  filter_upwards [hs'] with N hh
  intro t₀ ht₀ a ha hr g A j hj t ht _ hp hl
  refine (hh ht₀ a ha hr j hj t ht hp hl).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg g)]



end Critical.Shield.Method
