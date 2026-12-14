import FixedMass.PhysicalCoupledGeometricError

/-! The discarded local linear probe has a quadratic Gaussian tail.
It remains negligible after multiplying by the Poisson intensity. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass Topology

namespace FixedMass
noncomputable section

theorem eventually_physicalPoisson_localNoise_tail_le {c V : ℝ} (hc : 0 < c) (hV : 0 < V) :
    ∀ᶠ ε : ℝ in cutoffFilter, ∀ {r : ℝ}, 0 < ε → c*ε ≤ r →
      let L := logCutoff ε
      L^2*r⁻¹^4*(8*Real.exp (-(L^2/(2*V)))) ≤ Real.exp (-L) := by
  have hTail := eventually_poly_mul_exp_sqrt_quadratic_le
    (C := 8*c⁻¹^4) (p := (2 : ℕ)) (r := V⁻¹) (M := 1) (d := 4) (η := 1)
    (by positivity) (inv_pos.mpr hV) zero_le_one
  filter_upwards [tendsto_logCutoff_atTop.eventually hTail] with ε h
  intro r hε hr L
  have hPow := inv_radius_pow_le_of_microscopic_floor hε hc hr 4
  have hGauss : Real.sqrt (Real.exp (-(V⁻¹*L^2))) = Real.exp (-(L^2/(2*V))) := by
    rw [← Real.exp_half]
    congr 1
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring
  have hBound : (8*c⁻¹^4)*L^2*Real.exp (4*L)*Real.exp (-(L^2/(2*V))) ≤ Real.exp (-L) := by
    change (8*c⁻¹^4)*L^((2 : ℕ) : ℝ)*Real.exp (4*L)*Real.sqrt (1*Real.exp (-(V⁻¹*L^2))) ≤
      Real.exp (-(1*L)) at h
    simpa only [Real.rpow_natCast,hGauss,one_mul] using h
  calc
    _ ≤ L^2*(c⁻¹^4*Real.exp (4*L))*(8*Real.exp (-(L^2/(2*V)))) := by
      gcongr
      exact hPow
    _ = (8*c⁻¹^4)*L^2*Real.exp (4*L)*Real.exp (-(L^2/(2*V))) := by ring
    _ ≤ _ := hBound

theorem physicalPoisson_localNoise_main_le {L r pr : ℝ} (hL : 1 ≤ L) (hr : 0 < r) (hpr : 0 ≤ pr) :
    L^2*r⁻¹^4*(2*(L*r^2)*pr) ≤ 2*L^15*r⁻¹^2*pr := by
  have hR : r⁻¹^4*r^2 = r⁻¹^2 := by
    field_simp [hr.ne']
    <;> ring
  have hPower : L^3 ≤ L^15 := pow_le_pow_right₀ hL (by norm_num)
  calc
    _ = (2*L^3)*(r⁻¹^4*r^2)*pr := by ring
    _ = (2*L^3)*r⁻¹^2*pr := by rw [hR]
    _ ≤ _ := by gcongr

end
end FixedMass
