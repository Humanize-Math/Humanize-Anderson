import Critical.LoopJetRate

/-! Uniform logarithmic size on the microscopic window. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

open Modes

theorem log_cost :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ {ℓ : ℝ},
      1 ≤ ℓ → 2*ℓ^2 ≤ L^2 →
      |isotropic m L ℓ-d₀*Real.log ℓ| ≤ C := by
  obtain ⟨B,hB⟩ := identity_part m
  have hh := image_nonneg
  refine ⟨2*(imageCost+1)+32*m.radius^2+|d₀*B|,by
    linarith only [hh,sq_nonneg m.radius,abs_nonneg (d₀*B)],?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (8*m.radius)]
    with L hL hx
  intro ℓ ht hu
  have h := hB hL hx ht hu
  rw [mul_add] at h
  refine (abs_sub_le _ (d₀*Real.log ℓ+d₀*B) _).trans (add_le_add (h.trans ?_) ?_)
  · refine add_le_add ?_ (div_le_self (by positivity) (one_le_pow₀ ht))
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have hi : ℓ^2 ≤ L^2 := by linarith only [hu,sq_nonneg ℓ]
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*(imageCost+1))).trans_eq
      (by ring)
  rw [add_sub_cancel_left]

theorem log_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ {ℓ : ℝ} {Q : KineticMatrix},
      1 ≤ ℓ → 2*ℓ^2 ≤ L^2 → matrixCube Q (1/8) →
      HasSum (lattice m L⁻¹ ((L⁻¹*ℓ)^2) Q) (sumZ m L⁻¹ ((L⁻¹*ℓ)^2) Q) ∧
      |sumZ m L⁻¹ ((L⁻¹*ℓ)^2) Q| ≤ C*(1+Real.log ℓ) := by
  obtain ⟨C,hC,h⟩ := log_cost m
  have hc := zero_lt_one.trans_le hC
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (8*m.radius),h]
    with L hL hx hv
  intro ℓ Q ht hu hQ
  obtain ⟨hs,he⟩ := sum_compare m (by norm_num : (0:ℝ) ≤ 1/8)
    le_rfl hQ hL hx (zero_lt_one.trans_le ht) hu
  have hl := Real.log_nonneg ht
  have hb : |isotropic m L ℓ| ≤ C*(1+Real.log ℓ) := by
    have hz := abs_sub_le (isotropic m L ℓ) (d₀*Real.log ℓ) (0:ℝ)
    rw [sub_zero,sub_zero] at hz
    refine hz.trans ?_
    rw [abs_mul,abs_of_pos d₀_range.1,abs_of_nonneg hl,mul_add,mul_one]
    exact add_le_add (hv ht hu) (mul_le_mul_of_nonneg_right (d₀_range.2.trans hC) hl)
  refine ⟨hs,?_⟩
  have hz := abs_sub_le (sumZ m L⁻¹ ((L⁻¹*ℓ)^2) Q) (isotropic m L ℓ) 0
  rw [sub_zero,sub_zero] at hz
  linarith only [hz,hb,he,le_abs_self (isotropic m L ℓ)]

end Critical.TwoLoop.Return
