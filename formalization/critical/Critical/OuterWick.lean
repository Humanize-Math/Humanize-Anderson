import Critical.OuterPairs
import Critical.OuterCross
import Critical.OuterNoise
import Critical.OuterGaussian
import Critical.StaySeries

/-! The two crossed pairings for the untruncated noise. When the modes
coincide both pairings contribute. The within-pair contraction is removed
by centering before passing to the infinite series. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)

def monomial (l j : Grid 4) (x : Ω) := ξ φ W i j x * ξ φ W i (l-j) x

theorem noise_repr (j : Grid 4) (x : Ω) :
    (torusOperatorFourierBasis 1).repr (noise φ W i x) j = ξ φ W i j x := by
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  rfl

theorem diagonal_cov (k j : Grid 4) :
    rawCov φ W i (-k) j =
      (power P (noise φ W i) k : ℂ) * (if k = j then 1 else 0 : ℂ) := by
  by_cases h : k = j
  · subst j
    rw [raw_norm,if_pos rfl,mul_one,power]
    simp_rw [noise_repr]
  · rw [raw_zero,if_neg h,mul_zero]
    exact fun e => h (by simpa [← add_assoc] using congrArg (fun u => k + u) e.symm)

private theorem center_cross {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hi : Integrable (fun x => f x * g x) μ) :
    Integrable (fun x => (f x - ∫ w, f w ∂μ) * (g x - ∫ w, g w ∂μ)) μ ∧
    (∫ x, (f x - ∫ w, f w ∂μ) * (g x - ∫ w, g w ∂μ) ∂μ) =
      (∫ x, f x * g x ∂μ) - (∫ w, f w ∂μ) * (∫ w, g w ∂μ) := by
  simp_rw [sub_mul,mul_sub]
  have h₁ := hf.mul_const (∫ w, g w ∂μ)
  have h₂ := hg.const_mul (∫ w, f w ∂μ)
  exact ⟨(hi.sub h₁).sub (h₂.sub (integrable_const _)),by
    erw [integral_sub (hi.sub h₁) (h₂.sub (integrable_const
      ((∫ w, f w ∂μ) * ∫ w, g w ∂μ))),integral_sub hi h₁,
      integral_sub h₂ (integrable_const _),integral_const_mul,integral_mul_const]
    simp⟩

theorem wick_cross (l k j : Grid 4) :
    Integrable (fun x => conj (centeredPair P (monomial φ W i l) k x) *
      centeredPair P (monomial φ W i l) j x) (P : Measure Ω) ∧
    (∫ x, conj (centeredPair P (monomial φ W i l) k x) *
      centeredPair P (monomial φ W i l) j x ∂(P : Measure Ω)).re =
      twoPairs (power P (noise φ W i)) l k j := by
  have hi := ξ_four_integrable φ W i (-k) (-(l-k)) j (l-j)
  simp_rw [mul_assoc (ξ φ W i (-k) _ * _) (ξ φ W i j _)] at hi
  have hh := center_cross (ξ_two_integrable φ W i (-k) (-(l-k)))
    (ξ_two_integrable φ W i j (l-j)) hi
  simp only [centeredPair,monomial,map_sub,← integral_conj,map_mul,ξ_conj]
  refine ⟨hh.1,?_⟩
  rw [hh.2]
  simp_rw [← mul_assoc (ξ φ W i (-k) _ * _) (ξ φ W i j _)]
  rw [gaussian_four]
  change (rawCov φ W i (-k) (-(l-k)) * rawCov φ W i j (l-j) +
    rawCov φ W i (-k) j * rawCov φ W i (-(l-k)) (l-j) +
    rawCov φ W i (-k) (l-j) * rawCov φ W i (-(l-k)) j -
    rawCov φ W i (-k) (-(l-k)) * rawCov φ W i j (l-j)).re = _
  rw [add_assoc,add_sub_cancel_left]
  simp only [diagonal_cov,sub_right_inj,show l-k = j ↔ k = l-j by
    constructor
    · intro h
      rw [← h,sub_sub_cancel]
    · intro h
      rw [h,sub_sub_cancel]]
  unfold twoPairs
  split_ifs <;> simp
  ring

end Critical.Trajectory.FirstContact.Outer
