import FixedMass.RareResolventIdentity
import FixedMass.QuadraticTightnessTerminalProjection
import FixedMass.MarkedKernelForm

/-! Finite-scale tested equations for the rare weak limit. -/

open PAM4D
open scoped InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem effectivePotential_mul_cutoffGreen {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) :
    effectivePotential (cutoffGreen m τ hm hτ) U * cutoffGreen m τ hm hτ =
      U * screenedInverse m τ hm hτ U := by
  let K := cutoffGreen m τ hm hτ
  let X := Ring.inverse (1 - U * K)
  have h₁ : X - U * K * X = 1 :=
    by simpa only [X,sub_mul,one_mul] using Ring.mul_inverse_cancel _ hInv
  have h₂ : X - X * (U * K) = 1 :=
    by simpa only [X,mul_sub,mul_one] using Ring.inverse_mul_cancel _ hInv
  change (X * U) * K = U * (K * X)
  simpa only [sub_sub_cancel,mul_assoc] using congrArg (X - ·) (h₂.trans h₁.symm)

theorem cutoffGreen_mul_effectivePotential {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator) :
    cutoffGreen m τ hm hτ * effectivePotential (cutoffGreen m τ hm hτ) U =
      screenedInverse m τ hm hτ U * U := by
  simp only [effectivePotential,screenedInverse,mul_assoc]

/-- The exact finite-cutoff distribution equation of v9, §7.3. The later
potential is the earlier potential minus the accumulated positive additions. -/
theorem screened_exact_equation_of_later_solution {m τ b : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hb : 0 < b) (U B : UnitTorusOperator)
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) (u : UnitTorusDomain) (f : UnitTorusL2)
    (hEq : screenedOperator m b hm hb (U - B) u = f) :
    let K := cutoffGreen m τ hm hτ
    let P := massiveHeat m τ hτ
    let V := effectivePotential K U
    let Lj := freeCorrection m b hm hb
    let F := f - Lj u - B u
    bareDomainOperator m u + Lj u = f - B u + V (P u) + V (K F) := by
  intro K P V Lj F
  let Q := screenedOperator m τ hm hτ U
  let R := screenedInverse m τ hm hτ U
  let L := freeCorrection m τ hm hτ
  have hLater : bareDomainOperator m u + Lj u - (U u - B u) = f := hEq
  have hEarlier : Q u = L u + F := by
    change bareDomainOperator m u + L u - U u = L u + (f - Lj u - B u)
    rw [← hLater]
    abel
  have hApply := (screenedInverse_isDomainInverse hm hτ hInv).inverse_apply u
  change R (Q u) = (u : UnitTorusL2) at hApply
  have hFactor (g : UnitTorusL2) : U (R g) = V (K g) :=
    (DFunLike.congr_fun (effectivePotential_mul_cutoffGreen hm hτ hInv) g).symm
  have hHeat (g : UnitTorusL2) : K (L g) = P g := DFunLike.congr_fun
    (cutoffGreen_comp_correction hm hτ) g
  have hVu : U u = V (P u) + V (K F) := by
    calc
      U u = U (R (Q u)) := congrArg U hApply.symm
      _ = V (P u) + V (K F) := by rw [hFactor,hEarlier,map_add,map_add,hHeat]
  calc
    bareDomainOperator m u + Lj u = f - B u + U u := by rw [← hLater]; abel
    _ = _ := by rw [hVu]; abel

/-- The bounded realization of (S_eta^{-1}P_eta) for the actual
massless smoothing and massive free heat multiplier. -/
def rareCompensatedHeat (α m τ : ℝ) (hα : α < 1) (hτ : 0 < τ) : UnitTorusOperator :=
  (Real.exp (-(α * τ * m)) : ℂ) • massiveHeat m ((1 - α) * τ) (mul_pos (sub_pos.mpr hα) hτ)

theorem terminalSmoothing_mul_rareCompensatedHeat {α m τ : ℝ} (hα₀ : 0 ≤ α) (hα : α < 1) (hτ : 0 < τ) :
    terminalSmoothing α τ hα₀ hτ * rareCompensatedHeat α m τ hα hτ = massiveHeat m τ hτ := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [ContinuousLinearMap.mul_apply,terminalSmoothing_repr,rareCompensatedHeat,
    ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,massiveHeat_repr]
  let x := squareSum (periodicFrequency 1 k)
  have h : (Real.exp (-(α * τ * m)) : ℂ) * (Real.exp (-(α * τ * x)) : ℂ) *
      (Real.exp (-((1 - α) * τ) * (m + x)) : ℂ) = (Real.exp (-τ * (m + x)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp only [freeHeatSymbol,massiveFrequency, ← mul_assoc]
  exact congrArg (· * (torusOperatorFourierBasis 1).repr f k) h

/-- Testing the exact finite-cutoff equation combines both occurrences
of each later addition into the marked test with coefficient minus one. -/
theorem screened_exact_equation_test {m α τ b : ℝ}
    (hm : 0 < m) (hα₀ : 0 ≤ α) (hα : α < 1) (hτ : 0 < τ) (hb : 0 < b)
    (U B : UnitTorusOperator)
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (u : UnitTorusDomain) (f k : UnitTorusL2)
    (hEq : screenedOperator m b hm hb (U - B) u = f) :
    let K := cutoffGreen m τ hm hτ
    let V := effectivePotential K U
    let Lj := freeCorrection m b hm hb
    let S := terminalSmoothing α τ hα₀ hτ
    let H := rareCompensatedHeat α m τ hα hτ
    let W := (1 + K * V) * S
    ⟪S k,bareDomainOperator m u + Lj u⟫_ℂ =
      ⟪S k,f⟫_ℂ - ⟪W k,B u⟫_ℂ +
        ⟪(S * V * S) k,H u⟫_ℂ + ⟪(W - S) k,f - Lj u⟫_ℂ := by
  intro K V Lj S H W
  have hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ := effectivePotential_inner_symmetric hm hτ hInv hU
  have hS : ∀ x y, ⟪S x,y⟫_ℂ = ⟪x,S y⟫_ℂ := terminalSmoothing_inner_symmetric hα₀ hτ
  have hH (x : UnitTorusL2) : massiveHeat m τ hτ x = S (H x) :=
    (DFunLike.congr_fun (terminalSmoothing_mul_rareCompensatedHeat hα₀ hα hτ) x).symm
  have hTerm (x : UnitTorusL2) : ⟪S k,V (K x)⟫_ℂ = ⟪K (V (S k)),x⟫_ℂ := by
    rw [← hV (S k) (K x),← cutoffGreen_inner_symmetric hm hτ]
  have hLinear (x : UnitTorusL2) : ⟪S k,V (S x)⟫_ℂ = ⟪S (V (S k)),x⟫_ℂ := by
    rw [← hV (S k) (S x),← hS (V (S k)) x]
  rw [screened_exact_equation_of_later_solution hm hτ hb U B hInv u f hEq]
  rw [hH]
  simp only [W,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  rw [hTerm,hLinear]
  simp only [inner_sub_right]
  abel

end FixedMass
