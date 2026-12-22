import Critical.FastGrowthStep

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastClampStepOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e h R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {σ H M J E U V : ℝ} {S T : Modes.Sample Ω} {P Q : Ω → UnitTorusOperator}

theorem signal_positive (hxy : x ≤ y) (hu : radiusTime y ≤ 1/8)
    (hc : wireCost none*Real.sqrt (radiusTime y) ≤ 8*target none) :
    0 ≤ ∑' k, signal none x y k := by
  have hh := (abs_le.mp (signal_rate none hxy hu)).1
  unfold charge at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy)]

theorem unmarked (he : Remainder μ S s t x y a L P σ E)
    (hs : Secure S s a H) (ht : Secure S t a M) (hp : Mark P)
    (hxy : x ≤ y) (hu : radiusTime y ≤ 1/8)
    (hc : wireCost none*Real.sqrt (radiusTime y) ≤ 8*target none) :
    primary μ S s a ≤ primary μ S t a + E := by
  let b := primary μ S s a
  let v := velocity μ S s a L P σ
  have hg := (signal_sum none x y).hasSum.mul_left (b^2)
  have hh := ((signal_sum none x y).hasSum.mul_left (2*b*v)).add
    ((signal_sum (some L) x y).hasSum.mul_left (b^2))
  have hi := pair_limits ((hs.band_sum ht μ).sub hg) ((hs.bandMark_sum ht μ L hp σ).sub hh) he
  have hj := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hi)).1
  rw [hs.primary_step ht]
  linarith only [hj,mul_nonneg (sq_nonneg b) (signal_positive hxy hu hc)]

theorem unmarked_step (he : Remainder μ S s t x y a L P σ E)
    (hs : Secure S s a H) (ht : Secure S t a M) (hf : Secure T t a J)
    (hp : Mark P) (hq : Mark Q) (hxy : x ≤ y) (hu : radiusTime y ≤ 1/8)
    (hc : wireCost none*Real.sqrt (radiusTime y) ≤ 8*target none)
    (hi : Insertion μ S T t a L (changeScreen S s t a P) Q σ U V) :
    primary μ S s a ≤ primary μ T t a + debit E U V := by
  have hh := hi.cost ht hf (hs.transport_mark ht hp) hq
  have hj := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hh)).1
  unfold debit
  linarith only [hj,unmarked he hs ht hp hxy hu hc]

end Growth
end Critical.LinearFlow.Meter.Trace
