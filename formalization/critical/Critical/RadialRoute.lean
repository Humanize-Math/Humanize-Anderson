import Critical.RadialResume
import Critical.RadialInterior
import Critical.RadialInitial
import Critical.RadialSpacing
import Critical.RadialTime

/-! A sequence of shooting functions is obtained from the courses.
Continuation data are required only on intervals on which the earlier
measurements have survived and are equal to their terminal values. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialRouteFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan


namespace Vary
open MeanPath Shooting
variable {b : MassBox φ} {i : Cutoff} {n k : ℕ} {A : ℝ}
  {t : Launch W i b}
  {c : ℕ → ℝ → Course (Space Ω) m}
  {D : Set ℝ}


def Launch.plan (t : Launch W i b) (c : ℕ → ℝ → Course (Space Ω) m) (A : ℝ) (k : ℕ) :
    Trajectory.Plan where
  B := b.B
  I := b.ends i
  k := i.last+1-k
  F
    | 0 => t.F
    | n+1 => fun z => reading (c n z) P b.B A

structure Arrived (t : Launch W i b) (c : ℕ → ℝ → Course (Space Ω) m) (A : ℝ)
    (n : ℕ) (D : Set ℝ) : Prop where
  domain : D ⊆ points (b.ends i)
  first : ∀ z ∈ D, |t.F z| ≤ b.B
  stop : ∀ z ∈ D, t.sweep.stop z = t.sweep.last
  actual : ∀ z ∈ D, t.F z = t.sweep.a (z,t.sweep.last) / i.variance
  margin : ∀ z ∈ D, ∀ w ∈ t.sweep.I, |t.sweep.a (z,w)| < 5*b.B*i.variance
  values : ∀ l < n, ∀ z ∈ D, |reading (c l z) P b.B A| ≤ b.B
  past : ∀ l < n, ∀ z ∈ D, Interior (c l z) P b.B (reading (c l z) P b.B A)

theorem arrived_zero (hD : D ⊆ points (b.ends i)) (hf : ∀ z ∈ D, |t.F z| ≤ b.B) :
    Arrived t c A 0 D := by
  have hh (z) (hz : z ∈ D) := t.sweep.clipped (hD hz) b.pos.1 (hf z hz)
  refine ⟨hD,hf,fun z hz => (hh z hz).1,?_,?_,by simp,by simp⟩
  · intro z hz
    rw [← (hh z hz).1,← t.variance z (hD hz)]
    exact (hh z hz).2
  · intro z hz
    rw [← t.variance z (hD hz)]
    exact t.sweep.interior (hD hz) b.pos.1 (hf z hz)

structure Passage (t : Launch W i b) (c : ℕ → ℝ → Course (Space Ω) m) (L B J A : ℝ)
    (n : ℕ) (D : Set ℝ) : Prop where
  times : ∀ z ∈ D, (c n z).i.length = i.stopLength (n+1)
  valid : ∀ z ∈ D, AdmissibleRecord W φ q m L B J (c n z)
  regular : ∃ p : Series m P D, ∀ z ∈ D, p.course z = c n z
  motion : ∀ z ∈ D, Nonempty (Transfer (c n z) P b.B A
    ((t.plan c A 0).F n z) (-β*i.stopLength n))

def Passages (t : Launch W i b) (c : ℕ → ℝ → Course (Space Ω) m)
    (L B J A : ℝ) (k : ℕ) : Prop :=
  ∀ n < i.last+1-k, ∀ I : Interval, I.1 ≤ I.2 → Arrived t c A n (points I) →
    Passage t c L B J A n (points I)

end Vary
end Critical.Shield.Method
