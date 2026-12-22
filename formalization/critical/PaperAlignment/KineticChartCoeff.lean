import PaperAlignment.KineticChartPartial
import PaperAlignment.KineticChartImage

noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
set_option maxHeartbeats 960000
set_option maxRecDepth 3100


open Form (H)
variable {L : ℝ} [Fact (0 < L)]

def coeff (L : ℝ) [Fact (0 < L)] (k : Grid 4) : H →ₗ[ℝ] ℂ where
  toFun f := (torusOperatorFourierBasis L).repr (rareCenteredComplexRestrictionCLM L f) k
  map_add' f g := by rw [map_add,map_add];rfl
  map_smul' c f := by
    rw [map_smul,show c • rareCenteredComplexRestrictionCLM L f =
      (c:ℂ) • rareCenteredComplexRestrictionCLM L f by rfl,map_smul]
    rfl

theorem coeff_eq (k : Grid 4) (f : H) :
    coeff L k f = (torusOperatorFourierBasis L).repr (rareCenteredComplexRestriction L f) k := by
  simp only [coeff,LinearMap.coe_mk,AddHom.coe_mk,rareCenteredComplexRestrictionCLM_apply]

theorem coeff_partial (u : RareWeakPDETest)
    (hu : tsupport u.value ⊆ rareCenteredOpenCell L) (j : Fin 4) (k : Grid 4) :
    coeff L k (partialTest u j).asLp =
      Complex.I * (periodicFrequency L k j : ℂ) * coeff L k u.asLp := by
  rw [coeff_eq,coeff_eq]
  exact chart_partial L u j hu ((partial_inside u j).trans hu) k

theorem coeff_image (G : KineticMatrix) (u : RareWeakPDETest)
    (hu : tsupport u.value ⊆ rareCenteredOpenCell L) (k : Grid 4) :
    coeff L k (image G u) =
      (matrixForm G (periodicFrequency L k) : ℂ) * coeff L k u.asLp := by
  simp only [image,map_neg,map_sum,map_smul,matrixForm,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_partial _ ((partial_inside u j).trans hu),coeff_partial _ hu,
    Complex.real_smul]
  linear_combination -(G i j : ℂ) * (periodicFrequency L k i : ℂ) *
    (periodicFrequency L k j : ℂ) * coeff L k u.asLp * Complex.I_sq

end Critical.Modes.Anisotropic
