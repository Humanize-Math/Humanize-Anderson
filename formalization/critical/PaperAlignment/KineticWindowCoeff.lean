import PaperAlignment.KineticChartCoeff
import PaperAlignment.KineticChartDense
import Critical.AlarmKernelStrong

/-! Compact tests at arbitrary centers in the original torus. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


variable (b : Window)
local instance windowExpansionPos (b : Window) : Fact (0 < b.L) := ⟨b.lpos⟩

def zoom (k : Grid 4) : H →ₗ[ℝ] ℂ where
  toFun f := (torusOperatorFourierBasis 1).repr
    (torusTranslationIsometry (-b.z) (b.view.adjoint f)) k
  map_add' f g := by rw [map_add,map_add,map_add];rfl
  map_smul' c f := by
    rw [map_smul,show c • b.view.adjoint f = (c:ℂ) • b.view.adjoint f by rfl,
      map_smul,map_smul]
    rfl

theorem zoom_test (k : RareWeakPDETest)
    (hs : tsupport k.value ⊆ rareCenteredOpenCell b.L) (p : Grid 4) :
    zoom b p k.asLp = coeff b.L p k.asLp := by
  obtain ⟨u,hr,hu,_⟩ := exists_rareCenteredWeakPDETest_unit_domain b.L 1 zero_lt_one k hs
  have he : b.view (torusTranslationIsometry b.z u) = k.asLp := by
    rw [Window.view,chart_apply,← torusTranslationIsometry_symm,LinearIsometryEquiv.symm_apply_apply]
    apply rareCenteredUnitRealification_eq_of_rescaling_restriction b.L u k.asLp hu
    filter_upwards [(MemLp.coeFn_toLp _ : ⇑k.asLp =ᵐ[volume] k.value)] with x hx h'
    refine hx.trans (Classical.byContradiction fun hn => ?_)
    exact h' (rareCenteredOpenCell_subset b.L (hs (subset_tsupport k.value hn)))
  have ht := shift_real b.z hr
  have hh : b.view.adjoint k.asLp = torusTranslationIsometry b.z u := by
    rw [← he]
    exact chart_exact b.z b.L ht

  change (torusOperatorFourierBasis 1).repr
    (torusTranslationIsometry (-b.z) (b.view.adjoint k.asLp)) p = _
  rw [coeff_eq,hh,← torusTranslationIsometry_symm,LinearIsometryEquiv.symm_apply_apply,
    ← rareTorusRescaling_repr b.L u,hu]

theorem zoom_image (k : RareWeakPDETest)
    (hs : tsupport k.value ⊆ rareCenteredOpenCell b.L) (p : Grid 4) (G : KineticMatrix) :
    zoom b p (image G k) =
      (matrixForm G (periodicFrequency b.L p) : ℂ) * zoom b p k.asLp := by
  rw [zoom_test b k hs,← coeff_image G k hs]
  simp only [image,map_neg,map_sum,map_smul]
  simp_rw [zoom_test b _ ((partial_inside (partialTest k _) _).trans ((partial_inside k _).trans hs))]

end Critical.Modes.Anisotropic
