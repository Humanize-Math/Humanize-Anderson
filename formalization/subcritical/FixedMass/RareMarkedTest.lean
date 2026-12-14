import FixedMass.RareFiniteEquation
import FixedMass.ScreenedInverse

/-! Bounded adjoint tests for the finite-scale rare equation. -/

open PAM4D
open scoped InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

def rareInverseGreenSmoothingSymbol (α m τ : ℝ) (k : Grid 4) : ℝ :=
  (massiveFrequency m k + correctionSymbol τ (massiveFrequency m k)) *
    Real.exp (-(α * τ * squareSum (periodicFrequency 1 k)))

theorem rareInverseGreenSmoothingSymbol_bound {α m τ : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hτ : 0 < τ) (k : Grid 4) :
    |rareInverseGreenSmoothingSymbol α m τ k| ≤ m + τ⁻¹ + (α * τ)⁻¹ := by
  let y := squareSum (periodicFrequency 1 k)
  let s := α * τ
  let x := massiveFrequency m k
  let e := Real.exp (-(s * y))
  have hy : 0 ≤ y := squareSum_nonneg _
  have hs : 0 < s := mul_pos hα hτ
  have hx : 0 < x := massiveFrequency_pos hm k
  have hc : 0 ≤ correctionSymbol τ x := (correctionSymbol_pos hτ hx).le
  have he : 0 < e := Real.exp_pos _
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hy))
  have hD : y * e ≤ s⁻¹ := by
    change y * Real.exp (-(s * y)) ≤ s⁻¹
    have h : s * y ≤ Real.exp (s * y) := le_add_of_nonneg_right zero_le_one |>.trans
      (Real.add_one_le_exp (s * y))
    have h' := mul_le_mul_of_nonneg_right h he.le
    change (s * y) * Real.exp (-(s * y)) ≤ Real.exp (s * y) * Real.exp (-(s * y)) at h'
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_assoc] at h'
    simpa only [mul_one] using (le_inv_mul_iff₀ hs).2 h'
  change |(x + correctionSymbol τ x) * e| ≤ m + τ⁻¹ + s⁻¹
  rw [abs_of_nonneg (mul_nonneg (add_nonneg hx.le hc) he.le)]
  have hM : x * e ≤ m + s⁻¹ := by
    change (m + y) * e ≤ _
    rw [add_mul]
    exact add_le_add (mul_le_of_le_one_right hm.le he₁) hD
  have hC := (mul_le_of_le_one_right hc he₁).trans (correctionSymbol_le_inv_time hτ hx)
  rw [add_mul]
  linarith only [hM,hC]

/-- The bounded realization of (K_eta^{-1}S_eta). -/
def rareInverseGreenSmoothing (α m τ : ℝ) (hα : 0 < α) (hm : 0 < m) (hτ : 0 < τ) : UnitTorusOperator :=
  torusFourierMultiplier (L := 1) (fun k => (rareInverseGreenSmoothingSymbol α m τ k : ℂ))
    (by positivity : 0 ≤ m + τ⁻¹ + (α * τ)⁻¹)
    (fun k => by simpa only [Complex.norm_real,Real.norm_eq_abs] using
      rareInverseGreenSmoothingSymbol_bound hα hm hτ k)

theorem rareInverseGreenSmoothing_norm_le {α m τ : ℝ} (hα : 0 < α) (hm : 0 < m) (hτ : 0 < τ) :
    ‖rareInverseGreenSmoothing α m τ hα hm hτ‖ ≤ m + τ⁻¹ + (α * τ)⁻¹ :=
  torusFourierMultiplier_norm_le _ _ _

theorem cutoffGreen_mul_rareInverseGreenSmoothing {α m τ : ℝ} (hα : 0 < α) (hm : 0 < m) (hτ : 0 < τ) :
    cutoffGreen m τ hm hτ * rareInverseGreenSmoothing α m τ hα hm hτ = terminalSmoothing α τ hα.le hτ := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [ContinuousLinearMap.mul_apply,cutoffGreen_repr,rareInverseGreenSmoothing,
    torusFourierMultiplier_repr,terminalSmoothing_repr,rareInverseGreenSmoothingSymbol,
    ← mul_assoc,← Complex.ofReal_mul,← mul_assoc]
  rw [cutoffGreenSymbol_mul_regularized hτ (massiveFrequency_pos hm k),one_mul]

theorem screenedInverse_mul_rareInverseGreenSmoothing {α m τ : ℝ} (hα : 0 < α) (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) :
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα.le hτ
    let V := effectivePotential K U
    screenedInverse m τ hm hτ U * rareInverseGreenSmoothing α m τ hα hm hτ = (1 + K * V) * S := by
  intro K S V
  have hK : K * rareInverseGreenSmoothing α m τ hα hm hτ = S :=
    cutoffGreen_mul_rareInverseGreenSmoothing hα hm hτ
  have hR : screenedInverse m τ hm hτ U = K + K * V * K :=
    screenedInverse_eq_cutoff_add_effective hm hτ hInv
  rw [hR,add_mul,mul_assoc (K * V),hK,add_mul,one_mul]

theorem norm_rareMarkedTest_le_of_positive_gap {α m τ c : ℝ} (hα : 0 < α)
    (hm : 0 < m) (hτ : 0 < τ) (hc : 0 < c) (U : UnitTorusOperator)
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hGap : ∀ u : UnitTorusDomain, c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m τ hm hτ U u⟫_ℂ).re) :
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα.le hτ
    let V := effectivePotential K U
    ‖(1 + K * V) * S‖ ≤ c⁻¹ * (m + τ⁻¹ + (α * τ)⁻¹) := by
  intro K S V
  rw [← screenedInverse_mul_rareInverseGreenSmoothing hα hm hτ
    (screenedFactor_isUnit_of_positive_gap hm hτ hc U hU hGap)]
  exact (norm_mul_le _ _).trans (mul_le_mul
    (screenedInverse_of_positive_gap hm hτ hc U hU hGap).2
    (rareInverseGreenSmoothing_norm_le hα hm hτ) (norm_nonneg _) (inv_nonneg.mpr hc.le))

/-- The finite-scale polarization underlying the factor (mu)
multiplying the later additions in the limiting equation. -/
theorem rareMarkedTest_inner {α m τ : ℝ} (hα : 0 ≤ α) (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ) (u v : UnitTorusL2) :
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα hτ
    let W := (1 + K * effectivePotential K U) * S
    ⟪W u,W v⟫_ℂ = ⟪u,(S * effectiveMarked K U * S) v⟫_ℂ := by
  intro K S W
  let V := effectivePotential K U
  have hK : ∀ x y, ⟪K x,y⟫_ℂ = ⟪x,K y⟫_ℂ := cutoffGreen_inner_symmetric hm hτ
  have hS : ∀ x y, ⟪S x,y⟫_ℂ = ⟪x,S y⟫_ℂ := terminalSmoothing_inner_symmetric hα hτ
  have hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ := effectivePotential_inner_symmetric hm hτ hInv hU
  have hAdj (a b : UnitTorusL2) : ⟪W a,b⟫_ℂ = ⟪a,((S * (1 + V * K))) b⟫_ℂ := by
    change ⟪S a + K (V (S a)),b⟫_ℂ = ⟪a,S (b + V (K b))⟫_ℂ
    rw [inner_add_left,hK (V (S a)) b,hV (S a) (K b),← inner_add_right,hS]
  rw [hAdj]
  rfl

end FixedMass
