import Critical.FastThetaWick

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance scalarHeatOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}

/-- The fixed-reference variation has one insertion of the symbol, with
no variation of the heat factor used for the outer contraction. -/
def insertion (L : Coordinates.Kinetic) (t u : ℝ) (k : I) :=
  2*t^3*metricSymbol L k*freeHeatSymbol (u*t) (massiveFrequency 1 k)

def weighted (L : Coordinates.Kinetic) (t A B u : ℝ) (k : I) :=
  (A*u+B)*insertion L t u k

theorem insertion_eq (L : Coordinates.Kinetic) (t : ℝ) {u : ℝ} (hu : 0 < u) (k : I) :
    insertion L t u k = (2*t^2/u)*angle (u*t) L k := by
  unfold insertion angle
  field_simp
  ring

theorem weighted_block (L : Coordinates.Kinetic) (A B : ℝ)
    (ht : 0 < t) (hx : 1 ≤ x) (hy : y ≤ 3) : Block x y (weighted L t A B) := by
  obtain ⟨U,hu,h₀,hh⟩ := uniform_term (some L) ht (show 0 < 3*t by positivity)
  refine ⟨fun k => by unfold weighted insertion freeHeatSymbol; fun_prop,
    _,hu.mul_left ((3*|A|+|B|)*(2*t^2)),fun k u h => ?_⟩
  have hp := hx.trans h.1
  have hpu := zero_lt_one.trans_le hp
  have hq := h.2.trans hy
  have hs : ‖angle (u*t) L k‖ ≤ U k := by
    simpa only [term,norm_neg] using hh k (u*t)
      ⟨le_mul_of_one_le_left ht.le hp,mul_le_mul_of_nonneg_right hq ht.le⟩
  have hw : ‖A*u+B‖ ≤ 3*|A|+|B| := by
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hpu,mul_comm (3:ℝ) _]
    exact add_le_add (mul_le_mul_of_nonneg_left hq (abs_nonneg _)) le_rfl
  rw [weighted,insertion_eq L t hpu,norm_mul,norm_mul,Real.norm_of_nonneg
    (by positivity : 0 ≤ 2*t^2/u),mul_assoc]
  exact mul_le_mul hw (mul_le_mul (div_le_self (by positivity) hp) hs (norm_nonneg _)
    (by positivity)) (by positivity) (by positivity)

theorem weighted_rate (L : Coordinates.Kinetic) (A B : ℝ)
    (ht : 0 < t) (hu : t ≤ 1/12) {u : ℝ} (hl : 1 ≤ u) (hh : u ≤ 3) :
    |(∑' k, weighted L t A B u k) -
       (trMark L*continuum)*(A*u^(-2:ℤ)+B*u^(-3:ℤ))| ≤
       (3*|A|+|B|)*(4*spreadCost*Real.sqrt t*‖L‖) := by
  have hp := zero_lt_one.trans_le hl
  have he := angle_rate (mul_pos hp ht) ((mul_le_mul hh hu ht.le (by norm_num)).trans
    (by norm_num)) L
  have hs : Real.sqrt (u*t) ≤ 2*Real.sqrt t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt ht.le]
    exact mul_le_mul_of_nonneg_right (hh.trans (by norm_num)) ht.le
  let R := (u*t)^2*(∑' k, angle (u*t) L k) - trMark L/2*continuum
  have hr : |R| ≤ spreadCost*(2*Real.sqrt t)*‖L‖ :=
    he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs spreadCost_pos.le)
      (norm_nonneg _))
  have hw : |A*u+B| ≤ 3*|A|+|B| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hp,mul_comm (3:ℝ) _]
    exact add_le_add (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) le_rfl
  simp only [weighted,insertion_eq L t hp,tsum_mul_left,zpow_neg,zpow_ofNat]
  have hid : (A*u+B)*(2*t^2/u*(∑' k, angle (u*t) L k)) -
      trMark L*continuum*(A*(u^2)⁻¹+B*(u^3)⁻¹) = (A*u+B)*(2*R/u^3) := by
    unfold R
    field_simp
    ring
  rw [hid,abs_mul,abs_div,abs_of_pos (pow_pos hp 3),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul hw ((div_le_self (by positivity) (one_le_pow₀ hl)).trans
    ((mul_le_mul_of_nonneg_left hr zero_le_two).trans_eq (by ring))) (by positivity) (by positivity)

end Critical.LinearFlow.Meter.Trace
