import Critical.ContactProfile
import Critical.AlarmInvariant

/-! Regularity of the scalar score and reality of the matrix
heat profile, including anisotropic reference matrices. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

private theorem conjugate (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation f) k =
      conj ((torusOperatorFourierBasis 1).repr f (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
    unitTorusL2Conjugation_mode,neg_neg]

private theorem even_symbol (G : KineticMatrix) (k : Grid 4) :
    matrixSymbol G (-k) = matrixSymbol G k := by
  simp only [matrixSymbol,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]


theorem matrix_profile (G : KineticMatrix) (hG : matrixCube G (1/8)) (s : ℝ) :
    HeatProfile ((matrixHeat G hG).halfHeat s) := by
  refine ⟨?_,half_symm _ _,?_⟩
  · exact torusFourierMultiplier_norm_le _ _ _
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [RealAxis.HeatSymbol.halfHeat,torusFourierMultiplier_repr,
    conjugate,conjugate,torusFourierMultiplier_repr,map_mul,Complex.conj_ofReal]
  simp only [matrixHeat,even_symbol]

theorem conjugation_probe {f : UnitTorusL2} (hf : RealProbe f) :
    unitTorusL2Conjugation f = f := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe f,hf.1] with x hx h
  exact hx.trans (Complex.conj_eq_iff_im.mpr h)

namespace HeatProfile
variable {Z : Type} [MeasurableSpace Z] {g : ℝ} {D : UnitTorusOperator}
  (h : HeatProfile D) (hg : 0 < g) (f : UnitTorusL2) (b : Modes.Sample Z)
include h hg

theorem measured :
    Measurable (scalarValue D g f b) := by
  have he := two_measurable b h.symmetric (Real.rpow_nonneg hg.le (5/4:ℝ)) (pow_pos hg 5) f
  unfold scalarValue H
  exact Complex.continuous_re.measurable.comp
    (measurable_const.sub (measurable_const.mul he)).inv

theorem score_bound (v : Z) : |scalarValue D g f b v| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (H_bounds _ (h.positive hg f b v)).2.1

theorem crude (a : Modes.Sample Z) (v : Z) :
    |scalarValue D g f b v - scalarValue D g f a v| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (h.score_bound hg f b v)
    (h.score_bound hg f a v)).trans_eq (by norm_num))

end HeatProfile
end Critical.Trajectory.FirstContact
