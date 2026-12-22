import Critical.ContactObservations
import Critical.ContactArcSample
import Critical.ContactArcMoments
import Critical.ContactReflect

/-! A stopped course uses the activation induction strictly before
the selected arc. No information on later matrix elements or alarm
probabilities is needed. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm

/-- The scan uses the uniform induction consequence. Compactness
and the choice of a further subsequence can depend on the input
sequence. -/
structure AlarmTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {q : Plan β} (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (active : Course (Space Ω) m → ℕ → Prop) (J : ℝ) : Prop where
  family : Nonempty (Family m)
  uniform : TalentiSharpSobolev4 → 103 < m.H → 1 ≤ J → 8*(10*q.setup.δ)*J < 1/100 →
    ∃ T : ℝ, ∀ p : Course (Space Ω) m, scope p → T ≤ p.i.length →
      ∀ k ≤ p.r.k, (∀ j < k, (∀ i < j, p.trusted (law P : Measure (Space Ω)) i) → active p j) →
        ∀ j < k, p.trusted (law P : Measure (Space Ω)) j

theorem AlarmTests.of_prior {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
    {scope : Course (Space Ω) m → Prop} {active : Course (Space Ω) m → ℕ → Prop} {J : ℝ}
    (h : PriorObservations W φ m L B scope active J) : AlarmTests W φ m L B scope active J :=
  ⟨h.family,h.uniform⟩

structure Survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (L B : ℝ) where
  active : Course (Space Ω) m → ℕ → Prop
  J : ℝ
  tests : AlarmTests W φ m (L+1) B (fun p => p.Origin W φ (L+1) B) active J
  high : 103 < m.H
  lower : 1 ≤ J
  small : 8*(10*q.setup.δ)*J < 1/100

namespace Survey
variable {W φ q m} (d : Survey W φ q m L B)

def checkpoint (K : ℝ) (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (A : ℝ) : Prop :=
  let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
    h.good.2.1.1 r
  let past := fun j => ∀ i < j, a.trusted (law P : Measure (Space Ω)) i
  let F := m.track W φ q p r h
  |F 0 (r.logPoint 0)| < A ∧ r.Reaches F A ∧
  (∀ j < r.k, r.Below F A (j+1) → past j → d.active a j) ∧
  (∀ j < r.k, r.Below F A (j+1) → past (j+1) → r.StepBound F j (p.g^2)) ∧
  (∀ j (hj : j ≤ r.k) t (he : t ∈ r.arc j), r.Below F A j →
    (∀ y ∈ r.arc j, y < t → |F j y| < A) → |F j t| ≤ A + p.g^2 → past j →
      Nonempty ((m.physicalContact W φ q p r h (r.onArc hj he) ht hp hd).ArcMoments (Seed.product P)
        (m.atSection W φ q p r h (r.onArc hj he) ht hp hd) p.g K A))

def Reached (K : ℝ) (p : Record.Point N L) : Prop :=
  |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 ∧
  ∃ (r : Mesh q.setup N (micro (L+1) B p.i)) (A : ℝ),
    ∀ (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ), d.checkpoint K p r h ht hp hd A

include d in
theorem moving : MovingProbes m := (Classical.choice d.tests.family).moving

end Survey
end Critical.Shield.Method
