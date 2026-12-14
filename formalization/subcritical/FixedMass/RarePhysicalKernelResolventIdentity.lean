import FixedMass.PhysicalHeatDomainApproximation
import FixedMass.RareFiniteEquation

/-! The two smoothed kernels are tested inverse and inverse-square
matrix elements with the actual regularized free heat probes. -/

open PAM4D
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def rarePhysicalCutoffHeatProbe {m τ t : ℝ} (hm : 0 < m) (hτ : 0 < τ) (ht : 0 < t)
    (x : UnitTorus) : UnitTorusL2 :=
  regularizedFree m τ hm hτ (physicalHeatDomain ht x)

theorem cutoffGreen_rarePhysicalCutoffHeatProbe {m τ t : ℝ} (hm : 0 < m) (hτ : 0 < τ) (ht : 0 < t)
    (x : UnitTorus) :
    cutoffGreen m τ hm hτ (rarePhysicalCutoffHeatProbe hm hτ ht x) = physicalHeatVector ht x :=
  (cutoffGreen_isDomainInverse hm hτ).inverse_apply (physicalHeatDomain ht x)

theorem physicalHeatSmoothedKernel_effectivePotential_eq_cutoff_probes
    {m τ t : ℝ} (hm : 0 < m) (hτ : 0 < τ) (ht : 0 < t)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) (x y : UnitTorus) :
    let K := cutoffGreen m τ hm hτ
    let R := screenedInverse m τ hm hτ U
    let w := rarePhysicalCutoffHeatProbe hm hτ ht
    physicalHeatSmoothedKernel ht (effectivePotential K U) (x,y) = ⟪w x,(R-K) (w y)⟫_ℂ := by
  intro K R w
  have hR : R-K = K * effectivePotential K U * K := by
    rw [show R = K+K*effectivePotential K U*K from screenedInverse_eq_cutoff_add_effective hm hτ hInv]
    abel
  change ⟪physicalHeatVector ht x,effectivePotential K U (physicalHeatVector ht y)⟫_ℂ = _
  rw [hR]
  change _ = ⟪w x,K (effectivePotential K U (K (w y)))⟫_ℂ
  rw [← cutoffGreen_inner_symmetric hm hτ,cutoffGreen_rarePhysicalCutoffHeatProbe,
    cutoffGreen_rarePhysicalCutoffHeatProbe]

theorem physicalHeatSmoothedKernel_effectiveMarked_eq_cutoff_probes
    {m τ t : ℝ} (hm : 0 < m) (hτ : 0 < τ) (ht : 0 < t)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ f g, ⟪U f, g⟫_ℂ = ⟪f, U g⟫_ℂ) (x y : UnitTorus) :
    let K := cutoffGreen m τ hm hτ
    let R := screenedInverse m τ hm hτ U
    let w := rarePhysicalCutoffHeatProbe hm hτ ht
    physicalHeatSmoothedKernel ht (effectiveMarked K U) (x,y) = ⟪w x,(R*R) (w y)⟫_ℂ := by
  intro K R w
  let W := (1+R*U : UnitTorusOperator)
  have hW : W*K = R := by
    dsimp only [W]
    rw [add_mul,one_mul,← cutoffGreen_mul_effectivePotential hm hτ U]
    exact (screenedInverse_eq_cutoff_add_effective hm hτ hInv).symm
  have hw (z : UnitTorus) : W (physicalHeatVector ht z) = R (w z) := by
    rw [← cutoffGreen_rarePhysicalCutoffHeatProbe hm hτ ht z]
    exact DFunLike.congr_fun hW (w z)
  have hForm := effectiveMarked_inner_eq_solution_inner hm hτ hInv hU
    (physicalHeatVector ht x) (physicalHeatVector ht y)
  change physicalHeatSmoothedKernel ht (effectiveMarked K U) (x,y) =
    ⟪W (physicalHeatVector ht x),W (physicalHeatVector ht y)⟫_ℂ at hForm
  rw [hForm,hw,hw]
  exact domainInverse_inner_symmetric (screenedInverse_isDomainInverse hm hτ hInv)
    (screenedOperator_inner_symmetric hm hτ U hU) (w x) (R (w y))

end FixedMass
