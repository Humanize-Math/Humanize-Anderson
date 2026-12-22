import Critical.LoopScaleCos

/-! Uniform approximation of the signed density on [1/T,T]. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

variable (m : UnitTorusMollifier)
def spatialCost (m : UnitTorusMollifier) := span m*(imageCost+1)+span m^2

theorem spatial_nonneg : 0 ≤ spatialCost m := by
  have hh := image_nonneg
  have hs := span_nonneg m
  unfold spatialCost
  positivity

theorem spatial_error (hL : 0 < L) (hx : m.radius ≤ L/2) (hT : 1 ≤ T) (hu : T ≤ L^2)
    (ht : t ∈ Icc T⁻¹ T) (hd : Short d) {x : X} (hr : ‖x‖ ≤ m.radius) :
    |spatialDiff L t d x - spatialMain t d x| ≤ spatialCost m * T^2/L^2 := by
  have hp := zero_lt_one.trans_le hT
  have ht' := (inv_pos.mpr hp).trans_le ht.1
  have hn := normal_pos
  have hh := image_nonneg
  have hs := span_nonneg m
  have he : |euclidean t x| ≤ T := by
    unfold euclidean
    rw [abs_of_pos (by positivity)]
    refine (div_le_div_of_nonneg_right (exp_bound ht' x) ht'.le).trans ?_
    rw [one_div]
    exact (inv_le_comm₀ ht' hp).mpr ht.1
  have hb : |amplitude L d x| ≤ span m := by
    rw [abs_of_nonneg (amplitude_range L d x).1]
    exact (amplitude_range L d x).2.trans (phase_bound m hd hr)
  have hc : |amplitude L d x - phase d x^2| ≤ span m^2/L^2 := by
    refine (amplitude_error hL d x).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg L))
    rw [show 4 = 2*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (phase_bound m hd hr) 2
  have hm := massive_sub hL (hr.trans hx) ht' (ht.2.trans hu)
  have hz : |amplitude L d x * massive L t x - phase d x^2 * euclidean t x| ≤
      span m*((imageCost+1)/L^2)+span m^2/L^2*T := by
    rw [show ∀ a b c e : ℝ, a*b-c*e = a*(b-e)+(a-c)*e by intros;ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hb hm (abs_nonneg _) hs)
      (mul_le_mul hc he (abs_nonneg _) (by positivity))
  change |amplitude L d x * massive L t x / (normal*t) -
    phase d x^2 * euclidean t x / (normal*t)| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (mul_pos hn ht'),div_eq_mul_inv]
  have hi : (normal*t)⁻¹ ≤ T := (inv_le_comm₀ (by positivity) hp).mpr
    (ht.1.trans (le_mul_of_one_le_left ht'.le normal_lower))
  refine (mul_le_mul hz hi (inv_nonneg.mpr (by positivity)) (by positivity)).trans ?_
  unfold spatialCost
  rw [show (span m*((imageCost+1)/L^2)+span m^2/L^2*T)*T =
    (span m*(imageCost+1)*T+span m^2*T^2)/L^2 by field_simp;ring,add_mul]
  exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
    (by nlinarith only [hT]) (by positivity)) le_rfl) (sq_nonneg _)

end Critical.TwoLoop.Return.Difference
