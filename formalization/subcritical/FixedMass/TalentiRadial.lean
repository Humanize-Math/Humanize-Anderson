import FixedMass.TalentiCore
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Radial integrals for the sharp four-dimensional Sobolev profile. -/

open Filter MeasureTheory PAM4D Set
open scoped Topology

noncomputable section
namespace FixedMass

private theorem talentiWeight_radial (n : ℕ) :
    (∫ y : Coordinates 4, (talentiWeight y ^ n)⁻¹) =
      2 * Real.pi ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ 3 * ((1+r^2)^n)⁻¹ := by
  let E := EuclideanSpace ℝ (Fin 4)
  have hd : Module.finrank ℝ E = 4 := by simp [E]
  have hvol : (volume : Measure E).real (Metric.ball 0 1) = Real.pi ^ 2 / 2 := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) hd]
    norm_num [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 / 2)]
  rw [← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).integral_comp']
  calc
    _ = ∫ y : E, ((1 + ‖y‖ ^ 2) ^ n)⁻¹ := by
      apply integral_congr_ae
      refine .of_forall fun y ↦ ?_
      dsimp only
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 ↦ ℝ) y]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    _ = _ := by
      rw [integral_fun_norm_addHaar (volume : Measure E) (fun r ↦ ((1 + r ^ 2) ^ n)⁻¹),
        hd, hvol, nsmul_eq_mul, smul_eq_mul]
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, smul_eq_mul]
      ring

private theorem talenti_radial_inv_tendsto :
    Tendsto (fun r : ℝ ↦ (1+r^2)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ ↦ r^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (1:ℝ) h)

private theorem talenti_radial_inv_deriv (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1+x^2)⁻¹) (-(2*r)/(1+r^2)^2) r := by
  have h : HasDerivAt (fun x : ℝ ↦ 1+x^2) (2*r) r := by
    simpa using ((hasDerivAt_id r).pow 2).const_add 1
  exact h.inv (by positivity : 1 + r^2 ≠ 0)

private theorem talenti_radial_three :
    (∫ r in Ioi (0 : ℝ), r ^ 3 * ((1+r^2)^3)⁻¹) = 1/4 := by
  let u (r : ℝ) := (1+r^2)⁻¹
  let F (r : ℝ) := u r ^ 2 / 4 - u r / 2
  have htop : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto u atTop (𝓝 0) := talenti_radial_inv_tendsto
    simpa [F] using ((h.pow 2).div_const 4).sub (h.div_const 2)
  have hd (r : ℝ) (_ : r ∈ Ici (0:ℝ)) :
      HasDerivAt F (r ^ 3 * ((1+r^2)^3)⁻¹) r := by
    have h := talenti_radial_inv_deriv r
    convert ((h.pow 2).div_const 4).sub (h.div_const 2) using 1
    have hne : 1 + r^2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun r hr ↦ by
    have : 0 < r := hr
    positivity) htop]
  norm_num [F,u]

private theorem talenti_radial_four :
    (∫ r in Ioi (0 : ℝ), r ^ 3 * ((1+r^2)^4)⁻¹) = 1/12 := by
  let u (r : ℝ) := (1+r^2)⁻¹
  let F (r : ℝ) := u r ^ 3 / 6 - u r ^ 2 / 4
  have htop : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto u atTop (𝓝 0) := talenti_radial_inv_tendsto
    simpa [F] using ((h.pow 3).div_const 6).sub ((h.pow 2).div_const 4)
  have hd (r : ℝ) (_ : r ∈ Ici (0:ℝ)) :
      HasDerivAt F (r ^ 3 * ((1+r^2)^4)⁻¹) r := by
    have h := talenti_radial_inv_deriv r
    convert ((h.pow 3).div_const 6).sub ((h.pow 2).div_const 4) using 1
    have hne : 1 + r^2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun r hr ↦ by
    have : 0 < r := hr
    positivity) htop]
  norm_num [F,u]

theorem talentiWeight_three :
    Integrable (fun y : Coordinates 4 ↦ (talentiWeight y ^ 3)⁻¹) ∧
      (∫ y : Coordinates 4, (talentiWeight y ^ 3)⁻¹) = Real.pi ^ 2 / 2 := by
  have h : (∫ y : Coordinates 4, (talentiWeight y ^ 3)⁻¹) = Real.pi ^ 2 / 2 := by
    rw [talentiWeight_radial, talenti_radial_three]
    ring
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h⟩

theorem talentiWeight_four :
    Integrable (fun y : Coordinates 4 ↦ (talentiWeight y ^ 4)⁻¹) ∧
      (∫ y : Coordinates 4, (talentiWeight y ^ 4)⁻¹) = Real.pi ^ 2 / 6 := by
  have h : (∫ y : Coordinates 4, (talentiWeight y ^ 4)⁻¹) = Real.pi ^ 2 / 6 := by
    rw [talentiWeight_radial, talenti_radial_four]
    ring
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h⟩

end FixedMass
