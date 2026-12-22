import Critical.StaySup
import Critical.StayRank
import Critical.StayStationary
import FixedMass.ScreeningTranslate
import Mathlib.Probability.Distributions.Gaussian

/-!
# The maximum principle for the anisotropic heat operators

Each square in the symbol is implemented by an average of translations
against a one-dimensional Gaussian of variance 2t. Finite iteration
produces the full heat multiplier, including a final scalar for the mass.
This construction works for the entire recorded matrix cube.
-/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

private def dot (v : Coordinates 4) (k : Grid 4) :=
  ∑ j, periodicFrequency 1 k j * v j

private def along (v : Coordinates 4) (r : ℝ) : UnitTorus :=
  torusProjection4 1 (r • v)

private theorem phase (v : Coordinates 4) (k : Grid 4) (r : ℝ) :
    conj (torusOperatorModeFn 1 k (along v r)) =
      Complex.exp (((-dot v k:ℝ):ℂ) * (r:ℂ) * Complex.I) := by
  simp only [dot,along,torusOperatorModeFn,torusProjection4,inv_one,one_pow,
    Complex.ofReal_one,one_mul,map_prod,← Finset.sum_neg_distrib,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply,← Complex.exp_conj]
  congr 1
  simp only [periodicFrequency,gridPoint,div_one,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_intCast,Complex.ofReal_one,Complex.ofReal_neg,
    map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_intCast]
  ring

private theorem translated (v : Coordinates 4) (r : ℝ) {A : ℝ} {f : UnitTorusL2}
    (hf : f ∈ supBall A) : torusTranslationIsometry (along v r) f ∈ supBall A := by
  let z := along v r
  have hm : MeasurePreserving (fun y : UnitTorus => y-z) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      measurePreserving_add_right (volume : Measure UnitTorus) (-z)
  have h : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖f y‖ ≤ A := hf
  filter_upwards [torusTranslationIsometry_coe z f,hm.quasiMeasurePreserving.ae h]
    with y he hy
  change ‖torusTranslationIsometry z f y‖ ≤ A
  rw [he]
  exact hy

private theorem gaussian_phase (t : ℝ) (ht : 0 ≤ t) (v : Coordinates 4) (k : Grid 4) :
    (∫ r, conj (torusOperatorModeFn 1 k (along v r))
      ∂gaussianReal 0 ⟨2*t,by positivity⟩) =
      (freeHeatSymbol t ((dot v k)^2) : ℂ) := by
  simp_rw [phase]
  rw [← charFun_apply_real,charFun_gaussianReal,freeHeatSymbol,Complex.ofReal_exp]
  congr 1
  simp only [NNReal.coe_mk,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring

private theorem gaussian_step (t : ℝ) (ht : 0 ≤ t) (v : Coordinates 4)
    {A : ℝ} (ha : 0 ≤ A) {f : UnitTorusL2} (hf : f ∈ supBall A) :
    ∃ u ∈ supBall A, ∀ k, (torusOperatorFourierBasis 1).repr u k =
      (torusOperatorFourierBasis 1).repr f k * (freeHeatSymbol t ((dot v k)^2) : ℂ) := by
  let μ := gaussianReal 0 (⟨2*t,by positivity⟩ : ℝ≥0)
  let F (r : ℝ) := torusTranslationIsometry (along v r) f
  have hm : Measurable F := by
    refine measurable_by_fourier F (fun k => ?_)
    simp only [F,repr_shift,phase]
    exact (show Continuous _ by fun_prop).measurable
  have hF : ∀ᵐ r ∂μ, F r ∈ supBall A := .of_forall fun r => translated v r hf
  have hi := supBall_integrable ha hm hF
  refine ⟨∫ r, F r ∂μ,(supBall_convex A).integral_mem (supBall_closed A) hF hi,?_⟩
  intro k
  rw [show (torusOperatorFourierBasis 1).repr (∫ r, F r ∂μ) k =
      ∫ r, (torusOperatorFourierBasis 1).repr (F r) k ∂μ by
        simp only [HilbertBasis.repr_apply_apply,integral_inner hi]]
  simp_rw [F,repr_shift]
  rw [integral_const_mul]
  exact congrArg ((torusOperatorFourierBasis 1).repr f k * ·) (gaussian_phase t ht v k)

private theorem gaussian_steps (t : ℝ) (ht : 0 ≤ t) {I : Type} (v : I → Coordinates 4)
    {A : ℝ} (ha : 0 ≤ A) {f : UnitTorusL2} (hf : f ∈ supBall A) (s : Finset I) :
    ∃ u ∈ supBall A, ∀ k, (torusOperatorFourierBasis 1).repr u k =
      (torusOperatorFourierBasis 1).repr f k *
        (freeHeatSymbol t (∑ i ∈ s, (dot (v i) k)^2) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f,hf,fun k => by simp [freeHeatSymbol]⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨w,hw,hw'⟩ := gaussian_step t ht (v i) ha hu
    refine ⟨w,hw,fun k => ?_⟩
    rw [hw',he,Finset.sum_insert hi,mul_assoc,← Complex.ofReal_mul]
    simp only [freeHeatSymbol,← Real.exp_add,mul_add,add_comm]

theorem rank_contraction (t : ℝ) (ht : 0 ≤ t) {I : Type} [Fintype I] (v : I → Coordinates 4)
    {A : ℝ} (ha : 0 ≤ A) {f g : UnitTorusL2} (hf : f ∈ supBall A)
    (hg : ∀ k, (torusOperatorFourierBasis 1).repr g k =
      (freeHeatSymbol t (1 + ∑ i, (∑ j, periodicFrequency 1 k j * v i j)^2) : ℂ) *
        (torusOperatorFourierBasis 1).repr f k) : g ∈ supBall A := by
  obtain ⟨u,hu,he⟩ := gaussian_steps t ht v ha hf Finset.univ
  have heq : g = (Real.exp (-t):ℂ) • u := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [hg,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,he]
    simp only [freeHeatSymbol,dot,mul_add,mul_one,Real.exp_add,Complex.ofReal_mul]
    ring
  rw [heq]
  filter_upwards [hu,Lp.coeFn_smul (Real.exp (-t):ℂ) u] with y hy h
  rw [h,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans hy

/-- In the full elliptic cube each massive heat operator contracts
the essential supremum of an arbitrary bounded L² input. -/
theorem heat_maximum (G : KineticMatrix) (hG : matrixCube G (1/8)) :
    HeatMaximum G hG := by
  intro t ht f A ha hf
  obtain ⟨I,hI,v,hv⟩ := matrix_ranks G hG
  apply rank_contraction t ht v ha hf
  intro k
  rw [heatAt,torusFourierMultiplier_repr,max_eq_right ht,hv]

end Critical.Stay.Source
