import Critical.StayStationary
import Critical.StayBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The mean multiplier at low frequency

Translation covariance identifies the operator with the multiplier
of its scalar means. A signed displacement kernel controls both its
uniform norm and its variation from the zero mode. The displacement
is lifted to real coordinates so its Euclidean second moment can be
used directly.
-/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S g K : ℝ}

theorem mean_norm (a : Source Q d S) (hc : Covariant Q d)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ k, |a.μ k| ≤ B) : ‖a.M‖ ≤ B := by
  let m := fun k => (a.μ k:ℂ)
  have hm (k) : ‖m k‖ ≤ B := by
    rw [show m k = (a.μ k:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact h k
  let T : UnitTorusOperator := torusFourierMultiplier m hb hm
  have ht (k : Grid 4) : T (torusOperatorMode 1 k) = m k • torusOperatorMode 1 k := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext l
    rw [show T = torusFourierMultiplier m hb hm from rfl,torusFourierMultiplier_repr,
      map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases he : l = k
    · rw [he]
    · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
        (torusOperatorMode_orthonormal 1).inner_eq_zero he,mul_zero,mul_zero]
  have he : a.M = T := by
    apply ContinuousLinearMap.ext
    intro x
    have hx := (torusOperatorFourierBasis 1).hasSum_repr x
    apply (hx.mapL a.M).unique
    apply (hx.mapL T).congr_fun
    intro k
    simp only [map_smul,torusOperatorFourierBasis_apply,ht,a.M_mode k (a.diagonal hc k),m]
  rw [he]
  exact torusFourierMultiplier_norm_le m hb hm

def phaseArgument (k : Grid 4) (x : Coordinates 4) :=
  ∑ j : Fin 4, periodicFrequency 1 k j * x j

/-- A signed kernel is given by a real density against a positive
measure, allowing both atoms and densities on the lifted cell. -/
structure SmoothMean (a : Source Q d S) (g K : ℝ) : Prop where
  kernel : ∃ (ν : Measure (Coordinates 4)) (ρ : Coordinates 4 → ℝ),
    Integrable ρ ν ∧ Integrable (fun x => squareSum x * |ρ x|) ν ∧
    (∫ x, |ρ x| ∂ν) ≤ K/4*g^(29/16:ℝ) ∧
    (∫ x, squareSum x * |ρ x| ∂ν) ≤ S*g ∧
    ∀ k, a.μ k = ∫ x, Real.cos (phaseArgument k x) * ρ x ∂ν

private theorem cos_bound (k : Grid 4) (x : Coordinates 4) :
    |Real.cos (phaseArgument k x) - 1| ≤ frequency k * squareSum x := by
  have he : (phaseArgument k x)^2 ≤ frequency k * squareSum x :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (periodicFrequency 1 k) x
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
  linarith only [he,sq_nonneg (phaseArgument k x),
    Real.one_sub_sq_div_two_le_cos (x := phaseArgument k x)]

private theorem cos_integrable {ν : Measure (Coordinates 4)} {ρ : Coordinates 4 → ℝ}
    (hi : Integrable ρ ν) (k : Grid 4) :
    Integrable (fun x => Real.cos (phaseArgument k x) * ρ x) ν := by
  have hc : Continuous (fun x => Real.cos (phaseArgument k x)) := by
    unfold phaseArgument
    fun_prop
  refine hi.mono (hc.aestronglyMeasurable.mul hi.1) (.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

variable {a : Source Q d S}

theorem SmoothMean.scalar (h : SmoothMean a g K) (k : Grid 4) :
    |a.μ k| ≤ K/4*g^(29/16:ℝ) := by
  obtain ⟨ν,ρ,hi,_,hv,_,hr⟩ := h.kernel
  rw [hr,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (cos_integrable hi k).norm hi.abs ?_).trans hv)
  intro x
  change ‖Real.cos (phaseArgument k x) * ρ x‖ ≤ |ρ x|
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

theorem SmoothMean.difference (h : SmoothMean a g K) (k : Grid 4) :
    |a.μ k - a.μ 0| ≤ frequency k * (S*g) := by
  obtain ⟨ν,ρ,hi,hi₂,_,hm,hr⟩ := h.kernel
  have h₀ : a.μ 0 = ∫ x, ρ x ∂ν := by
    simp [hr,phaseArgument,periodicFrequency,gridPoint]
  have hf : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h₀,hr,← integral_sub (cos_integrable hi k) hi,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono ((cos_integrable hi k).sub hi).norm
    (hi₂.const_mul (frequency k)) ?_).trans ?_
  · intro x
    change ‖Real.cos (phaseArgument k x)*ρ x - ρ x‖ ≤ _
    rw [← sub_one_mul,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_right (cos_bound k x) (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm hf

theorem SmoothMean.bounds (h : SmoothMean a g K) (hc : Covariant Q d)
    (hg : 0 < g) (hu : g ≤ 1) (hs : 0 < S) (ht : S ≤ g^4) (hk : 0 < K) :
    ‖a.M‖ ≤ K/4*g^(29/16:ℝ) ∧ (∀ k ∈ lowBox g, |a.μ k - a.μ 0| ≤ g^2) := by
  refine ⟨a.mean_norm hc (by positivity) h.scalar,?_⟩
  intro k hlow
  have hv : frequency k ≤ g⁻¹ := by linarith only [(mem_lowBox hg).mp hlow]
  refine (h.difference k).trans
    ((mul_le_mul_of_nonneg_right hv (mul_pos hs hg).le).trans ?_)
  rw [mul_left_comm,inv_mul_cancel₀ hg.ne',mul_one]
  exact ht.trans (pow_le_pow_of_le_one hg.le hu (by decide : 2 ≤ 4))

end Critical.Stay.Source
