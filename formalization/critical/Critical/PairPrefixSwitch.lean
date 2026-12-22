import Critical.PairPrefixTail

/-! Uniform pre-decision estimate, including the right endpoint from
the left. The control constant is chosen before the bootstrap height. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairPrefixSwitchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PairBefore (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J C : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j < a.r.k, ∀ t ∈ a.r.arc j, nearCap a P A g j t → priorSafe a P j →
      loadAt μ₀ (courseField a j t) 2 t ≤ C*g^2

theorem pair_before (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (rates : Contact.Rates) (e : TailRange), e.z ≤ 1 →
      MeanControl W φ q m L B J rates e → PairBefore W φ m L B J C rates := by
  obtain ⟨C,hC,hs⟩ := start_pair_bound W φ m L J hm hb
  refine ⟨pairBudget β C,add_nonneg (le_max_of_le_left hC) (by norm_num),?_⟩
  intro rates e hu h
  let S : Course (Space Ω) m → Prop := fun _ => True
  filter_upwards [hs,h.retained_pair_bound hu hm hmv hb S,h.pre_advance hu hm,
    pair_tail_cost q.setup.loss.pos.le,eventually_ge_atTop (2:ℝ)] with N h₁ h₂ h₃ h₄ hn
  intro a ha hr g A j hj t ht hc hp
  subst N
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  have he : CapPrefix W φ L B J rates b := ⟨hr,hc.1,hp⟩
  exact reach_cases (b := b) hr.origin hr.corridor hn ht (h₃ (b := b) rfl hr hp t ht hc)
    (h₄ hr.corridor) (h₁ (b := b) hr rfl) (h₂ b rfl he)

end Critical.Shield.Method
