import Critical.AlarmPriorSmooth
import Critical.AlarmFluxMixCubicLimit

/-! The cubic marginal before the retained cut is the only marked input for
the sequential threshold estimate. -/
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

def PrefixCubic (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
    Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
    Timing v → ∀ step : ∀ n, (v n).Retained, Mark.MixedThird step

theorem PrefixControl.priorCubic (h : PrefixControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hs : PrefixCubic W φ q m L B J rates)
    (hanchor : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
      Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
      ∀ step : ∀ n, (v n).Retained, Anchors W φ (L+1) B step) :
    PriorTests W φ m (L+1) B (CourseRange W φ m L B) (ObservedRecord W φ q m L B J rates) K := by
  refine h.priorSmooth hl hb d hK ?_ hanchor
  intro v hv ha t step
  obtain ⟨r⟩ := AdmissibleRecord.reference hv (fun n => (ha n).1)
  exact (hs v hv ha t step).smooth (hanchor v hv ha step) r (fun n => (ha n).1.origin) hv
    d.profiles (lt_min e.top zero_lt_one) (min_le_right _ _) e.rate e.strength (h.capped hv ha)

end Critical.Shield.Method



