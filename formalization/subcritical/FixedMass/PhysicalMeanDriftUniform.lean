import FixedMass.PhysicalCouplingLogRates
import FixedMass.PhysicalMeanMassError

/-! The leading ordinary mean drift constant is independent of the
mean band. The terms that depend on the band vanish after normalization. -/

open Filter Function MeasureTheory Set
open scoped Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem eventually_physicalMeanDrift_uniform_of_projected
    {strength m B Z C D A P : ℝ} (hStrength : 0 < strength) (hm : 0 ≤ m)
    (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (k : ℕ) :
    ∀ᶠ ε in cutoffFilter,
      let g := coupling strength ε
      let Λ := (1+Real.log (logCutoff ε))^k
      ∀ {s r z : ℝ} {a b d : ℂ}, 0 ≤ s → 0 < r → r ≤ terminalPhysicalRadius ε →
      ‖a‖ ≤ A*g^2 → ‖b‖ ≤ B*g^2 → z ≤ Z*g^2*Real.exp (-2*s)+P*Λ^2*g^4 →
      ‖d-(2*a+(2*heatContractionConstant : ℝ)*b)‖ ≤
        C*z+(D*Real.exp (-(16*r^2)⁻¹)+2*heatContractionConstant*(m*r^2))*‖b‖+2*‖a‖^2 →
      ‖d-2*a‖ ≤ (C*Z+2*heatContractionConstant*B+1)*g^2 := by
  have hHeat := heatContractionConstant_pos.le
  let K := 16*D+2*heatContractionConstant*m
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let R (ε : ℝ) :=
    C*P*((1+Real.log (logCutoff ε))^k*coupling strength ε)^2+
      K*B*(terminalPhysicalRadius ε)^2+2*A^2*(coupling strength ε)^2
  have hR : Tendsto R cutoffFilter (𝓝 0) := by
    have h₁ := ((tendsto_logCutoff_power_mul_coupling strength k).pow 2).const_mul (C*P)
    have h₂ := (tendsto_terminalPhysicalRadius_zero.pow 2).const_mul (K*B)
    have h₃ := ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul (2*A^2)
    simpa only [R,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using (h₁.add h₂).add h₃
  filter_upwards [hR.eventually_le_const zero_lt_one] with ε hRε
  intro g Λ s r z a b d hs hr hRad ha hb hz hd
  have hExp : Real.exp (-2*s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz' : z ≤ Z*g^2+P*Λ^2*g^4 :=
    hz.trans (add_le_add_right (mul_le_of_le_one_right (by positivity) hExp) _)
  have hImage : Real.exp (-(16*r^2)⁻¹) ≤ 16*r^2 := by
    have hρ : 0 < 16*r^2 := by positivity
    have h := Real.add_one_le_exp ((16*r^2)⁻¹)
    have h' : (16*r^2)⁻¹ ≤ Real.exp ((16*r^2)⁻¹) := by linarith
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (inv_pos.mpr hρ)).mpr h' |>.trans_eq (inv_inv _)
  have hTerm :
      D*Real.exp (-(16*r^2)⁻¹)+2*heatContractionConstant*(m*r^2) ≤ K*(terminalPhysicalRadius ε)^2 :=
    ((add_le_add_right (mul_le_mul_of_nonneg_left hImage hD) _).trans_eq (by dsimp only [K]; ring)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hRad 2) hK)
  have hErrB := mul_le_mul hTerm hb (norm_nonneg _) (by positivity : 0 ≤ K*(terminalPhysicalRadius ε)^2)
  have hErrA := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2) (by norm_num : (0:ℝ) ≤ 2)
  have hErrZ := mul_le_mul_of_nonneg_left hz' hC
  have hMix : ‖(2*heatContractionConstant : ℝ)*b‖ ≤ (2*heatContractionConstant*B)*g^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*heatContractionConstant)).trans_eq (by ring)
  have hSum : d-2*a = (d-(2*a+(2*heatContractionConstant : ℝ)*b))+(2*heatContractionConstant : ℝ)*b := by ring
  rw [hSum]
  refine (norm_add_le _ _).trans ((add_le_add hd hMix).trans ?_)
  refine (add_le_add (add_le_add (add_le_add hErrZ hErrB) hErrA) le_rfl).trans ?_
  calc
    _ = (C*Z+2*heatContractionConstant*B)*g^2+R ε*g^2 := by
      change _ = _+(C*P*(Λ*g)^2+K*B*(terminalPhysicalRadius ε)^2+2*A^2*g^2)*g^2
      ring
    _ ≤ (C*Z+2*heatContractionConstant*B)*g^2+1*g^2 :=
      add_le_add_left (mul_le_mul_of_nonneg_right hRε (sq_nonneg g)) _
    _ = _ := by ring

end FixedMass
