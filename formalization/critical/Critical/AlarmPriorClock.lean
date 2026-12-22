import Critical.AlarmPriorMode
import Critical.AlarmFluxClock

/-! The marked input on admissible records can be taken to concern
only the smooth mixed contraction. All initial and jump terms, and the
conversion into the tests on both sides of the cut, are automatic. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}





def PrefixDrift (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
    Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
    Timing v → Tendsto (fun n => Mark.driftCost (v n)) atTop (𝓝 0)

theorem PrefixDrift.mode (h : PrefixDrift W φ q m L B J rates)
    (hb : 0 < B) (d : Family m) (hK : 1 < (β/6)^(1/4:ℝ)*K) :
    PrefixMode W φ q m L B J K rates := by
  intro v hv ha t
  exact (Mark.endpoint_bound (fun n => (ha n).1.origin) d.profiles d.moving hv
    (by positivity) hb (Boot.size_record hv (fun n => (ha n).1)) hK (h v hv ha t)).frequently

theorem PrefixControl.priorDrift (h : PrefixControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hdrift : PrefixDrift W φ q m L B J rates)
    (hanchor : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
      Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
      ∀ step : ∀ n, (v n).Retained, Anchors W φ (L+1) B step) :
    PriorTests W φ m (L+1) B (CourseRange W φ m L B) (ObservedRecord W φ q m L B J rates) K :=
  h.priorMode hl hb d (hdrift.mode hb d hK) hanchor

end Critical.Shield.Method

