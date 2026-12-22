import Critical.JointValue
import Critical.ReadoutStep
import Mathlib.Analysis.BoundedVariation

/-! A resolvent difference along a mass line. The error contains the
variation of every insertion beyond the scalar mass. The Lipschitz
constant can grow arbitrarily with the fixed cutoff. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout TopologicalSpace
open scoped FixedMass InnerProductSpace Topology NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z]

structure Response (A : ℝ → Z → Hamiltonian) where
  R : ℝ → Z → Operator
  measurable : ∀ c, Measurable (R c)
  inverse : ∀ c z, IsDomainInverse (A c z) (R c z)
  symmetric : ∀ c z (x y : UnitTorusDomain),
    ⟪A c z x,(y : UnitTorusL2)⟫_ℂ = ⟪(x : UnitTorusL2),A c z y⟫_ℂ
  B : ℝ
  positive : 0 ≤ B
  bound : ∀ c z, ‖R c z‖ ≤ B
  L : ℝ
  nonneg : 0 ≤ L
  change : ∀ c d z (x : UnitTorusDomain),
    ‖A d z x - A c z x‖ ≤ L * |d-c| * ‖(x : UnitTorusL2)‖

namespace Response
variable {A : ℝ → Z → Hamiltonian} (h : Response A)

def u (c : ℝ) (z : Z) := h.R c z zeroMode
def point (c : ℝ) (z : Z) : UnitTorusDomain := ⟨h.u c z,(h.inverse c z).inDomain _⟩
def value (c : ℝ) (z : Z) := (⟪zeroMode,h.u c z⟫_ℂ).re
def pair (c d : ℝ) (z : Z) := (⟪h.u c z,h.u d z⟫_ℂ).re
def feedback (c d : ℝ) (z : Z) :=
  (⟪h.u c z,(A d z (h.point d z) - A c z (h.point d z)) -
    ((d-c:ℝ):ℂ) • h.u d z⟫_ℂ).re

theorem solves (c : ℝ) (z : Z) : A c z (h.point c z) = zeroMode :=
  (h.inverse c z).apply_inverse _

theorem feedback_eq (c d : ℝ) (z : Z) :
    h.feedback c d z = h.value c z - h.value d z - (d-c)*h.pair c d z := by
  have he : ⟪h.u c z,A c z (h.point d z)⟫_ℂ = ⟪zeroMode,h.u d z⟫_ℂ := by
    rw [← h.solves c z]
    exact (h.symmetric c z (h.point c z) (h.point d z)).symm
  have hf : (⟪h.u c z,zeroMode⟫_ℂ).re = (⟪zeroMode,h.u c z⟫_ℂ).re := by
    rw [← inner_conj_symm]
    rfl
  rw [feedback,h.solves,inner_sub_right,inner_sub_right,he,inner_smul_right,
    Complex.sub_re,Complex.sub_re,hf,Complex.re_ofReal_mul]
  rfl

theorem norm_u (c : ℝ) (z : Z) : ‖h.u c z‖ ≤ h.B := by
  exact ((h.R c z).le_opNorm zeroMode).trans (by rw [zeroMode_unit,mul_one]; exact h.bound c z)

theorem measurable_u (c : ℝ) : Measurable (h.u c) :=
  (h.measurable c).apply_continuousLinearMap _

theorem norm_sub_u (c d : ℝ) (z : Z) :
    ‖h.u c z - h.u d z‖ ≤ h.B^2 * h.L * |c-d| := by
  have hb : 0 ≤ h.B := (norm_nonneg _).trans (h.norm_u d z)
  have hl := h.nonneg
  have he : h.u c z - h.u d z =
      h.R c z (A d z (h.point d z) - A c z (h.point d z)) := by
    rw [map_sub,h.solves,(h.inverse c z).inverse_apply]
    rfl
  rw [he]
  refine ((h.R c z).le_opNorm _).trans ?_
  refine (mul_le_mul (h.bound c z) (h.change c d z _) (norm_nonneg _) hb).trans ?_
  change h.B * (h.L * |d-c| * ‖h.u d z‖) ≤ _
  rw [abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.norm_u d z)
    (by positivity)) hb).trans_eq (by ring)

theorem pair_diff (c x y : ℝ) (z : Z) :
    |h.pair c x z - h.pair c y z| ≤ h.B * (h.B^2*h.L*|x-y|) := by
  have hb : 0 ≤ h.B := (norm_nonneg _).trans (h.norm_u c z)
  rw [pair,pair,← Complex.sub_re,← inner_sub_right]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul (h.norm_u c z) (h.norm_sub_u x y z) (norm_nonneg _) hb))

variable (μ : Measure Z) [IsProbabilityMeasure μ]

theorem int_value (c : ℝ) : Integrable (h.value c) μ :=
  Schedule.entry_integrable μ (h.measurable c) (h.bound c)

theorem int_pair (c d : ℝ) : Integrable (h.pair c d) μ := by
  have hb := h.positive
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hp : Continuous (fun p : UnitTorusL2 × UnitTorusL2 => (⟪p.1,p.2⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
  have hm : Measurable (h.pair c d) :=
    hp.measurable.comp ((h.measurable_u c).prodMk (h.measurable_u d))
  refine (integrable_const (h.B*h.B)).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,pair]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul (h.norm_u c z) (h.norm_u d z) (norm_nonneg _) hb))

theorem feedback_mean (c d : ℝ) :
    (∫ z, h.feedback c d z ∂μ) = (∫ z, h.value c z ∂μ) - (∫ z, h.value d z ∂μ) -
      (d-c)*(∫ z, h.pair c d z ∂μ) := by
  simp_rw [h.feedback_eq]
  have hv : Integrable (fun z => h.value c z - h.value d z) μ :=
    (h.int_value μ c).sub (h.int_value μ d)
  rw [integral_sub hv ((h.int_pair μ c d).const_mul _),
    integral_sub (h.int_value μ c) (h.int_value μ d),integral_const_mul]

theorem pair_continuous (c : ℝ) : Continuous (fun d => ∫ z, h.pair c d z ∂μ) := by
  have hb := h.positive
  have hl := h.nonneg
  suffices LipschitzWith ⟨h.B*(h.B^2*h.L),by positivity⟩
      (fun d => ∫ z, h.pair c d z ∂μ) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,← integral_sub (h.int_pair μ c x) (h.int_pair μ c y),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := h.B*(h.B^2*h.L*|x-y|))
    (.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact h.pair_diff _ _ _ _
  · rw [measureReal_univ_eq_one,mul_one]
    dsimp
    exact le_of_eq (by ring)

def mean (k c : ℝ) := (k⁻¹)^2 * ((∫ z, h.value c z ∂μ) - k)

theorem lipschitz (k : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (h.mean μ k) := by
  have hl := h.nonneg
  refine ⟨⟨(k⁻¹)^2*(h.B^2*h.L),by positivity⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [Real.dist_eq,Real.dist_eq,mean,mean,← mul_sub,sub_sub_sub_cancel_right,
    abs_mul,abs_of_nonneg (sq_nonneg _),← integral_sub (h.int_value μ x) (h.int_value μ y),
    ← Real.norm_eq_abs]
  change _ ≤ (k⁻¹)^2*(h.B^2*h.L)*|x-y|
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (norm_integral_le_of_norm_le_const (C := h.B^2*h.L*|x-y|)
    (.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs,value,value,← Complex.sub_re,← inner_sub_right]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (by rw [zeroMode_unit,one_mul]; exact h.norm_sub_u _ _ _))
  · rw [measureReal_univ_eq_one,mul_one]

end Response
end Critical.Trajectory.Chart
