import Critical.FastThetaWick

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaArcOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

def signal (J : Token) (x y : ℝ) (k : I) := ∫ u in Ioc x y, wire J (radiusTime u) k

def charge (J : Token) (x y : ℝ) := wireCost J*Real.sqrt (radiusTime y)*(y-x)

theorem radius_order : Monotone radiusTime := fun _ _ h =>
  pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h) _

variable (J : Token)

theorem wire_times (x y : ℝ) : Block x y (fun t => wire J (radiusTime t)) := by
  have hh := wire_block J (pos x) (pos y)
  obtain ⟨U,hu,h⟩ := hh.major
  exact ⟨fun k => (hh.cont k).comp (by unfold radiusTime; fun_prop : Continuous radiusTime),
    U,hu,fun k t ht => h k _ ⟨radius_order ht.1,radius_order ht.2⟩⟩

theorem signal_sum (x y : ℝ) : Summable (signal J x y) :=
  (wire_times J x y).total.summable

theorem signal_rate (hxy : x ≤ y) (hu : radiusTime y ≤ 1/8) :
    |(∑' k, signal J x y k) - 8*target J*(y-x)| ≤ charge J x y := by
  have hh := wire_times J x y
  have he (t : ℝ) (ht : t ∈ Ioc x y) :
      |(∑' k, wire J (radiusTime t) k)-8*target J| ≤ wireCost J*Real.sqrt (radiusTime y) := by
    exact (wire_rate J (pos t) ((radius_order ht.2).trans hu)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (radius_order ht.2)) (wireCost_nonneg J))
  have hg := close_integral hxy hh.integrates (integrable_const (8*target J)) he
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hxy,smul_eq_mul,mul_comm (y-x)] at hg
  rw [show (∑' k, signal J x y k) = _ from hh.total.tsum_eq]
  exact hg

variable {J}

theorem displaced_rate (hxy : x ≤ y) (hu : radiusTime y ≤ 1/8) (A : ℝ) :
    |(∑' k, signal J x y k) - A*(y-x)| ≤
      charge J x y + |8*target J-A| *(y-x) := by
  refine (abs_sub_le _ (8*target J*(y-x)) _).trans (add_le_add (signal_rate J hxy hu) ?_)
  rw [←sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy)]

end Critical.LinearFlow.Meter.Trace
