import FixedMass.CovarianceClockErrorRate
import FixedMass.PhysicalCouplingLogRates

/-! A logarithmic arity envelope yields the covariance clock error rate
uniformly over all truncations of the physical schedule. -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

theorem physicalOrdinaryCovariance_envelope {strength L r R A K D I : ℝ} (p : ℕ)
    (hStrength : 0 ≤ strength) (hL : 1 ≤ L) (hr : 0 ≤ r) (hR : r ≤ R)
    (hA : 1 ≤ A) (hK : 1 ≤ K) (hD : 0 ≤ D) (hI : 0 ≤ I) :
    let g := strength*L^(-1/2:ℝ)
    let Λ := A*(1+Real.log L)^p
    let Γ := K*Λ^5
    let C := (D+I+1)*(K*A^5)^2
    let E := C*covarianceClockErrorRate strength (10*p) L R
    D*(Γ^2*(L*g^5+g^4+g^3)+L*g^4*r^2+L^(-3:ℝ)) ≤ E ∧
      I*Λ*g^3 ≤ E := by
  intro g Λ Γ C E
  let l := 1+Real.log L
  let H := K*A^5
  let x := L*g^5+g^4+g^3
  let y := L*g^4*r^2+L^(-3:ℝ)
  let Y := L*g^4*R^2+L^(-3:ℝ)
  have hl : 1 ≤ l := by dsimp only [l]; linarith only [Real.log_nonneg hL]
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hA)
  have hH₂ : 1 ≤ H^2 := one_le_pow₀ hH
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hg : 0 ≤ g := mul_nonneg hStrength (Real.rpow_nonneg hL₀ _)
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hyY : y ≤ Y := add_le_add_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hR _) (by positivity)) _
  have hΓ : Γ^2 = H^2*l^(10*p) := by
    change (K*(A*l^p)^5)^2 = (K*A^5)^2*l^(10*p)
    rw [mul_pow (A : ℝ),← mul_assoc,mul_pow (K*A^5),← pow_mul,← pow_mul,
      show p*(5*2) = 10*p by omega]
  have hE : E = C*(l^(10*p)*x+Y) := by
    dsimp only [E,covarianceClockErrorRate,l,x,Y,g]
    ring
  have hD' : D*H^2 ≤ C := mul_le_mul_of_nonneg_right (by linarith only [hI]) (sq_nonneg _)
  have hC : D ≤ C := (le_mul_of_one_le_right hD hH₂).trans hD'
  constructor
  · rw [hE]
    change D*(Γ^2*x+L*g^4*r^2+L^(-3:ℝ)) ≤ _
    rw [add_assoc]
    change D*(Γ^2*x+y) ≤ _
    rw [hΓ]
    calc
      D*(H^2*l^(10*p)*x+y) = (D*H^2)*(l^(10*p)*x)+D*y := by ring
      _ ≤ C*(l^(10*p)*x)+C*Y := add_le_add
        (mul_le_mul_of_nonneg_right hD' (mul_nonneg (pow_nonneg (zero_le_one.trans hl) _) hx))
        (mul_le_mul hC hyY hy (hD.trans hC))
      _ = C*(l^(10*p)*x+Y) := by ring
  · have hA' : A ≤ H^2 :=
      ((pow_one A).symm.le.trans (pow_le_pow_right₀ hA (by decide : (1:ℕ) ≤ 5))).trans
        ((le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hA) 5) hK).trans
          ((pow_one H).symm.le.trans (pow_le_pow_right₀ hH (by decide : (1:ℕ) ≤ 2))))
    have hI' : I*A ≤ C :=
      (mul_le_mul_of_nonneg_left hA' hI).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hD]) (sq_nonneg _))
    have hp : l^p ≤ l^(10*p) := pow_le_pow_right₀ hl (by omega)
    have hx' : g^3 ≤ x := le_add_of_nonneg_left (by positivity)
    have hY : 0 ≤ Y := hy.trans hyY
    rw [hE]
    calc
      I*Λ*g^3 = (I*A)*(l^p*g^3) := by dsimp only [Λ,l]; ring
      _ ≤ C*(l^(10*p)*x) := mul_le_mul hI'
        (mul_le_mul hp hx' (pow_nonneg hg _) (pow_nonneg (zero_le_one.trans hl) _))
        (by positivity) (hD.trans hC)
      _ ≤ C*(l^(10*p)*x+Y) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hY) (hD.trans hC)

theorem eventually_physicalOrdinaryCovariance_envelope_small (strength A K : ℝ) (p : ℕ) :
    ∀ᶠ ε in cutoffFilter,
      (K*(A*(1+Real.log (logCutoff ε))^p)^5)^2*coupling strength ε ≤ 1 := by
  refine (eventually_logCutoff_power_sq_mul_coupling_le strength (p*5) (K*A^5)
    (by norm_num : (0:ℝ) < 1)).mono ?_
  intro ε h
  rw [mul_pow (A : ℝ),← mul_assoc,← pow_mul]
  exact h

end FixedMass
