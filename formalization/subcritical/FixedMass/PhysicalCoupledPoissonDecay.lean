import FixedMass.PhysicalCoupledPoissonNumerical
import FixedMass.ScaleBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The three scalar decay mechanisms in the physical Poisson
interpolation: the LD budget, ordinary exponential truncation and the
Gaussian-count exceptional event. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass Topology

namespace FixedMass
noncomputable section

theorem eventually_poly_mul_exp_neg_le_exp {C p γ η : ℝ} (hγ : η < γ) :
    ∀ᶠ L : ℝ in atTop, C*L^p*Real.exp (-(γ*L)) ≤ Real.exp (-(η*L)) := by
  have hD : 0 < γ-η := sub_pos.mpr hγ
  have hLim : Tendsto (fun L : ℝ ↦ C*(L^p*Real.exp (-(γ-η)*L))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (γ-η) hD).const_mul C
  filter_upwards [hLim.eventually_lt_const (show (0 : ℝ) < 1 from zero_lt_one)] with L hL
  have hSmall : C*(L^p*Real.exp (-(γ-η)*L)) ≤ 1 := hL.le
  have hEq : C*L^p*Real.exp (-(γ*L)) =
      (C*(L^p*Real.exp (-(γ-η)*L)))*Real.exp (-(η*L)) := by
    rw [mul_assoc C, mul_assoc C, mul_assoc (L ^ p), ← Real.exp_add]
    congr 3 <;> ring
  rw [hEq]
  exact (mul_le_mul_of_nonneg_right hSmall (Real.exp_nonneg _)).trans_eq (one_mul _)

theorem eventually_poly_mul_exp_sqrt_quadratic_le {C p r M d η : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, C*L^p*Real.exp (d*L)*Real.sqrt (M*Real.exp (-(r*L^2))) ≤
      Real.exp (-(η*L)) := by
  have hCoeff : ∀ᶠ L : ℝ in atTop,
      (C*Real.sqrt M)*L^p*Real.exp (-((η+1)*L)) ≤ Real.exp (-(η*L)) :=
    eventually_poly_mul_exp_neg_le_exp (by linarith)
  filter_upwards [hCoeff,eventually_ge_atTop (0 : ℝ),eventually_ge_atTop (2*(d+(η+1))/r)] with L hL hL₀ hSize
  have hSize' : 2*(d+(η+1)) ≤ r*L := by
    rw [mul_comm r L]
    exact (div_le_iff₀ hr).mp hSize
  have hGaussian := exp_mul_sqrt_quadratic_tail_le hM hL₀ hSize'
  calc
    _ = (C*L^p)*(Real.exp (d*L)*Real.sqrt (M*Real.exp (-(r*L^2)))) := by ring
    _ ≤ (C*L^p)*(Real.sqrt M*Real.exp (-((η+1)*L))) :=
      mul_le_mul_of_nonneg_left hGaussian (mul_nonneg hC (Real.rpow_nonneg hL₀ _))
    _ = (C*Real.sqrt M)*L^p*Real.exp (-((η+1)*L)) := by ring
    _ ≤ _ := hL

theorem physical_poisson_scale_contribution_le {ε c r I γ A p : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hc : 0 < c) (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 2*(1-scaleFraction ε c r)+γ ≤ I) :
    A*(logCutoff ε)^p*r⁻¹^2*Real.exp (-I*logCutoff ε) ≤
      (A*c⁻¹^2)*(logCutoff ε)^p*Real.exp (-γ*logCutoff ε) := by
  have h := scale_exponential_cost (k := 2) hε hε₁ hc hr (by exact_mod_cast hB)
  let L := logCutoff ε
  calc
    _ = (A*L^p)*(r⁻¹^2*Real.exp (-I*L)) := by dsimp only [L]; ring
    _ ≤ (A*L^p)*(c⁻¹^2*Real.exp (-γ*L)) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg hA (Real.rpow_nonneg (logCutoff_pos hε hε₁).le _))
    _ = _ := by dsimp only [L]; ring

end
end FixedMass
