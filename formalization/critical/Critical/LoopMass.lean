import Critical.LoopImageSum

/-! The reference mass and the noncentral images cost one
uniform bound in the integrand of the time triangle. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D
local notation "X" => Coordinates 4
variable {L t : ℝ} {x : X} {k : Grid 4}

def massive (L t : ℝ) (x : X) := Real.exp (-t/L^2) * period L t x

theorem massive_meas (L : ℝ) : Measurable (fun z : ℝ × X => massive L z.1 z.2) := by
  have hh : Measurable (fun z : ℝ × X => periodHeat4Real L z.1 z.2) := by
    refine (Measurable.ennreal_tsum (fun k : Grid 4 => ?_)).ennreal_toReal
    change Measurable (fun z : ℝ × X => ENNReal.ofReal (euclideanHeat4 z.1 (z.2 + gridPoint L k)))
    unfold euclideanHeat4 squareSum
    fun_prop
  unfold massive period
  exact Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) hh)

theorem mass_cost (hL : 0 < L) (ht : 0 < t) (x : X) :
    |Real.exp (-t/L^2) - 1| * |euclidean t x| ≤ 1/L^2 := by
  have he : Real.exp (-t/L^2) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
  have hl := Real.add_one_le_exp (-t/L^2)
  have hc : |Real.exp (-t/L^2)-1| ≤ t/L^2 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    rw [neg_div] at hl ⊢
    linarith only [hl]
  have hu : |euclidean t x| ≤ 1/t := by
    unfold euclidean
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (squareSum_nonneg x)) (by positivity))) ht.le
  exact (mul_le_mul hc hu (abs_nonneg _) (by positivity)).trans_eq (by field_simp;ring)

theorem massive_sub (hL : 0 < L) (hx : ‖x‖ ≤ L/2) (ht : 0 < t) (hu : t ≤ L^2) :
    |massive L t x - euclidean t x| ≤ (imageCost+1)/L^2 := by
  obtain ⟨hl,hh⟩ := period_sub hL hx ht hu
  have he : Real.exp (-t/L^2) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
  unfold massive
  rw [show ∀ a b c : ℝ, a*b-c = a*(b-c)+(a-1)*c by intros;ring,add_div]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_pos (Real.exp_pos _)]
  exact add_le_add ((mul_le_of_le_one_left hl he).trans hh) (mass_cost hL ht x)

end Critical.TwoLoop.Return
