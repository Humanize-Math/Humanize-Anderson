import Critical.AlarmPriorCubic
import Critical.AlarmFluxMixThirdBound

/-! The marked covariance does not add a prefix hypothesis.
The ordinary point bounds and the previously surveyed alarms
supply the third-order error in its evolution. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance priorCompleteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

theorem PrefixControl.third (h : PrefixControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) : PrefixCubic W φ q m L B J rates := by
  intro v hv ha _ step
  exact Mark.mixed_third (step := step) d.profiles d.moving e.strength
    (lt_min e.top zero_lt_one) (min_le_right _ _) e.rate (fun n => (ha n).1.origin) hv
    (h.capped hv ha) hb (by positivity) (Boot.size_record hv (fun n => (ha n).1))

theorem PrefixControl.mixed (h : PrefixControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m)
    (hanchor : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
      Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
      ∀ step : ∀ n, (v n).Retained, Anchors W φ (L+1) B step) :
    PrefixMixed W φ q m L B J rates := by
  intro v hv ha t step
  obtain ⟨r⟩ := AdmissibleRecord.reference hv (fun n => (ha n).1)
  have ho n := (ha n).1.origin
  have h₀ := hanchor v hv ha step
  have h₁ := (h.third hb d v hv ha t step).smooth h₀ r ho hv
    d.profiles (lt_min e.top zero_lt_one) (min_le_right _ _) e.rate e.strength (h.capped hv ha)
  exact h₁.anchors d.profiles d.moving hv r h₀ ho

theorem PrefixControl.priorComplete (h : PrefixControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hanchor : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
      Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
      ∀ step : ∀ n, (v n).Retained, Anchors W φ (L+1) B step) :
    PriorTests W φ m (L+1) B (CourseRange W φ m L B) (ObservedRecord W φ q m L B J rates) K :=
  h.priorCubic hl hb d hK (h.third hb d) hanchor

end Critical.Shield.Method

