import Critical.AlarmForceFlow

/-! Keep the two distinct middle pairings separate before taking
absolute values. Their integrated contributions coincide by reality. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest Modes
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


namespace Force
variable {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}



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


theorem joined_real {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : a = matrixHeat G hG) (x : ℝ) (p q : UnitTorus) :
    joined a x q p = joined a x p q := by
  have hc (v : UnitTorusL2) :
      unitTorusL2Conjugation (connector a x v) = connector a x (unitTorusL2Conjugation v) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [conjugate,repr_connector,repr_connector,conjugate,map_mul,Complex.conj_ofReal]
    simp only [multiplier,ha,matrixHeat,even_symbol]
  have he : ((joined a x q p).re:ℂ) = joined a x q p :=
    physicalHeatSmoothedKernel_real_of_conjugation (eighth x) (connector a x) hc q p
  calc
    _ = conj (joined a x q p) := by rw [← he,Complex.conj_ofReal]
    _ = _ := joined_conj _ _ _ _

def both (x b : ℝ) (p q : UnitTorus) (y : Pair) :=
  ((b^2:ℝ):ℂ) * (line x p q y + line x q p y)

theorem both_int (a : RealAxis.HeatSymbol) (x b : ℝ) (p q : UnitTorus) :
    Integrable (fun y => kernel a x y * both x b p q y) volume := by
  refine (((line_int a x p q).add (line_int a x q p)).const_mul
    ((b^2:ℝ):ℂ)).congr (.of_forall fun y => ?_)
  simp only [Pi.add_apply,both,← mul_add]
  ring

theorem both_eq {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : a = matrixHeat G hG) (x b : ℝ) (p q : UnitTorus) :
    (∫ y, kernel a x y * both x b p q y) = 2 * ((b^2:ℝ):ℂ) * joined a x p q := by
  have he : (∫ y, kernel a x y * both x b p q y) =
      ((b^2:ℝ):ℂ)*(joined a x p q + joined a x q p) := by
    rw [← line_eq,← line_eq,← integral_add (line_int _ _ _ _) (line_int _ _ _ _),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [both,← mul_add,mul_left_comm]
  rw [he,joined_real hG ha x p q]
  ring

def midError (μ : Measure Z) (V : Z → UnitTorusOperator) (x b : ℝ)
    (p q : UnitTorus) (y : Pair) :=
  covariance μ (fun z => split V x unitVector z y)
    (fun z => evaluation μ V x z p * conj (evaluation μ V x z q)) - both x b p q y

theorem Inputs.mid_le (h : Inputs V D a x) (μ : Measure Z) [IsProbabilityMeasure μ]
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (ha : a = matrixHeat G hG)
    (b : ℝ) (p q : UnitTorus) :
    ‖middle μ V a x p q - 2*((b^2:ℝ):ℂ)*joined a x p q‖ ≤
      expense a x (midError μ V x b p q) := by
  obtain ⟨_,hp⟩ := h.point μ p
  obtain ⟨_,hq⟩ := h.point μ q
  rw [← both_eq hG ha]
  exact h.error_le μ _ (hp.product hq.conjugate) _ (both_int _ _ _ _ _)

namespace Inputs
variable (h : Inputs V D a x) (h₀ : ∀ p, (∫ z, evaluation μ D x z p ∂μ) = 0)
include h h₀
theorem three_symmetric {G : KineticMatrix} (hG : matrixCube G (1/8)) (ha : a = matrixHeat G hG) (b : ℝ) (p q : UnitTorus) :
    ‖threeForce μ V D x p q - ((b^2:ℝ):ℂ) *
      (4 * joined a x p q + 2 * (multiplier a x 0:ℂ) * bare x p q)‖ ≤
      expense a x (outerError μ V x b p q) + expense a x (outerError μ V x b q p) +
      expense a x (midError μ V x b p q) := by
  let c := ((b^2:ℝ):ℂ)
  let d := (multiplier a x 0:ℂ)
  let e (r s : UnitTorus) := edge μ V a x r s - c*(joined a x r s+d*bare x r s)
  have he : threeForce μ V D x p q - c * (4 * joined a x p q + 2 * d * bare x p q) =
      e p q + conj (e q p) + (middle μ V a x p q - 2*c*joined a x p q) := by
    unfold e c d
    rw [h.three_split h₀,map_sub,map_mul,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
      joined_conj,bare_conj]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (h.outer_le μ _ _ _) ?_)) (h.mid_le μ hG ha _ _ _))
  rw [Complex.norm_conj]
  exact h.outer_le μ _ _ _

end Inputs
end Force
end Critical.Shield.Alarm.Mass
