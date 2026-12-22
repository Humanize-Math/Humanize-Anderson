import Critical.ContactMeanGoal

/-! Initial portions of a course used during the continuation argument. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure MeanUpTo {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (j : ℕ) (x K : ℝ) (e : TailRange) : Prop where
  past : ∀ i < j, ∀ y ∈ a.r.arc i,
    MeanBound a P i y (coupling a.i.strength a.i.ε) ∧ PeelPoints a P i y e.f e.z K e.c
  present : ∀ y ∈ a.r.arc j, y ≤ x →
    MeanBound a P j y (coupling a.i.strength a.i.ε) ∧ PeelPoints a P j y e.f e.z K e.c

def PairStep (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, nearCap a P A g j t → priorSafe a P j →
      MeanUpTo a P j t K e → loadAt μ₀ (courseField a j t) 2 t ≤ rates.L*g^2/2

theorem MeanUpTo.earlier {j i : ℕ} {x y : ℝ} (h : MeanUpTo a P j x K e) (hi : i < j) :
    MeanUpTo a P i y K e :=
  ⟨fun l hl => h.past l (hl.trans hi),fun s hs _ => h.past i hi s hs⟩

end Critical.Shield.Method
