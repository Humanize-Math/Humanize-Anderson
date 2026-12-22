import Critical.FastClampTable

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance arcClockStepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 210000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {W N σ ε : ℝ} {S : Table Ω} {E F G : ℕ → ℝ} {i : ℕ}


variable {H M J c U V : ℝ} {S₀ T : Modes.Sample Ω} {P Q : Ω → UnitTorusOperator}
  [IsProbabilityMeasure μ]

theorem clock_upper_step (he : Remainder μ S₀ s t x y a L P σ e)
    (hs : Secure S₀ s a H) (ht : Secure S₀ t a M) (hf : Secure T t a J)
    (hp : Mark P) (hq : Mark Q) (hxy : x ≤ y) (hu : radiusTime y ≤ 1/8)
    (hc : 8*target none + wireCost none*Real.sqrt (radiusTime y) ≤ c)
    (hi : Insertion μ S₀ T t a L (changeScreen S₀ s t a P) Q σ U V) :
    primary μ T t a ≤ primary μ S₀ s a + (primary μ S₀ s a)^2*(c*(y-x)) + debit e U V := by
  let b := primary μ S₀ s a
  let v := velocity μ S₀ s a L P σ
  have hg := (signal_sum none x y).hasSum.mul_left (b^2)
  have hh := ((signal_sum none x y).hasSum.mul_left (2*b*v)).add
    ((signal_sum (some L) x y).hasSum.mul_left (b^2))
  have hr := pair_limits ((hs.band_sum ht μ).sub hg) ((hs.bandMark_sum ht μ L hp σ).sub hh) he
  have hj := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hr)).2
  have he' : (∑' k, signal none x y k) ≤ c*(y-x) := by
    have h₀ := (abs_le.mp (signal_rate none hxy hu)).2
    unfold charge at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy)]
  have hid := hi.cost ht hf (hs.transport_mark ht hp) hq
  have h₁ := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hid)).2
  unfold debit
  linarith only [hj,h₁,hs.primary_step (μ:=μ) ht,mul_le_mul_of_nonneg_left he' (sq_nonneg b)]

end Growth
end Critical.LinearFlow.Meter.Trace
