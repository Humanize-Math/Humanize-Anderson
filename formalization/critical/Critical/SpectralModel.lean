import Critical.Interpolated
import Critical.EigenSeries

/-!
Sections 6 and 15. Use the actual eigenvectors of an operator with a
constant Gaussian shift. A small change of the kinetic coefficients and a
bounded potential give control of the free generator on every eigenvector.
-/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

abbrev SpectralBasis := HilbertBasis ℕ ℂ UnitTorusL2
abbrev SpectralOperator := UnitTorusDomain →ₗ[ℂ] UnitTorusL2

/-- A compressed trace with a finite-rank projection specified by its
diagonal in the eigenbasis. The entries need not take just the values 0,1. -/
def dampedTrace {Z : Type*} (W t : ℕ → Z → ℝ) (g : ℝ) (x : Z × ℝ) :=
  ∑' i : ℕ, W i x.1 * (1+(t i x.1-g*x.2)^2)⁻¹

variable {Z : Type*} [MeasurableSpace Z] {W t : ℕ → Z → ℝ} {g : ℝ}

omit [MeasurableSpace Z] in
theorem dampedTrace_bounds {D : ℝ} (h : ∀ i z, 0 ≤ W i z)
    (hs : ∀ z, ∀ J : Finset ℕ, ∑ i ∈ J, W i z ≤ D)
    (x : Z × ℝ) (J : Finset ℕ) :
    (∑ i ∈ J, W i x.1 * (1+(t i x.1-g*x.2)^2)⁻¹) ≤ dampedTrace W t g x ∧
      dampedTrace W t g x ≤ D := by
  let f (i : ℕ) := W i x.1 * (1+(t i x.1-g*x.2)^2)⁻¹
  have hn (i) : 0 ≤ f i := mul_nonneg (h i _) (by positivity)
  have he (K : Finset ℕ) : ∑ i ∈ K, f i ≤ D := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hs x.1 K)
    exact mul_le_of_le_one_right (h i _) (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (t i x.1-g*x.2)]))
  have hi := summable_of_sum_le hn he
  exact ⟨hi.sum_le_tsum J (fun i _ => hn i),hi.tsum_le_of_sum_le he⟩

theorem dampedTrace_integrable {D : ℝ} (h : ∀ i z, 0 ≤ W i z)
    (hs : ∀ z, ∀ J : Finset ℕ, ∑ i ∈ J, W i z ≤ D)
    (hw : ∀ i, Measurable (W i)) (ht : ∀ i, Measurable (t i))
    (p : ProbabilityMeasure Z) (g : ℝ) :
    Integrable (dampedTrace W t g) (normalProduct p : Measure (Z × ℝ)) := by
  have hm : Measurable (dampedTrace W t g) := by
    let f (i : ℕ) (x : Z × ℝ) := W i x.1 * (1+(t i x.1-g*x.2)^2)⁻¹
    have hf (i : ℕ) : Measurable (f i) :=
      ((hw i).comp measurable_fst).mul ((measurable_const.add
        ((((ht i).comp measurable_fst).sub (measurable_const.mul measurable_snd)).pow_const
          (2:ℕ))).inv)
    refine measurable_of_tendsto_metrizable' (f := fun J : Finset ℕ => fun x => ∑ i ∈ J, f i x)
        atTop (fun J => Finset.measurable_sum J (fun i _ => hf i)) (tendsto_pi_nhds.mpr ?_)
    intro x
    have hh : Summable (fun i => f i x) := by
      refine summable_of_sum_le (fun i => mul_nonneg (h i _) (by positivity)) (c := D) ?_
      intro K
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hs x.1 K)
      exact mul_le_of_le_one_right (h i _) (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (t i x.1-g*x.2)]))
    exact hh.hasSum
  refine (integrable_const D).mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
  have hh := dampedTrace_bounds (g := g) (t := t) h hs x ∅
  rw [Real.norm_of_nonneg (by simpa using hh.1 : 0 ≤ dampedTrace W t g x)]
  exact hh.2

/-- A self-adjoint operator represented by its orthonormal eigenbasis.
The clipping set is used only for the size of the perturbation.
The diagonal and the eigenvectors depend only on the residual noise. -/
structure SpectralModel (Z : Type*) [MeasurableSpace Z] (ν : Law) (N : ℝ) where
  p : ProbabilityMeasure Z
  X : Z × ℝ → Fourier
  measurable : Measurable X
  law : (normalProduct p : Measure (Z × ℝ)).map X = (ν : Measure Fourier)
  clip : Set (Z × ℝ)
  g : ℝ
  v : Z → SpectralBasis
  t : ℕ → Z → ℝ
  mt : ∀ i, Measurable (t i)
  A : Z × ℝ → SpectralOperator
  mem : ∀ z i, v z i ∈ UnitTorusDomain
  eig : ∀ x i, A x ⟨v x.1 i, mem x.1 i⟩ = ((t i x.1 - g*x.2 : ℝ) : ℂ) • v x.1 i
  kinetic : ∀ x ∉ clip, ∀ f : UnitTorusDomain,
    ‖A x f - torusFreeGenerator 1 f‖ ≤
      ‖torusFreeGenerator 1 f‖ / 2 + Real.exp (6*N)*‖(f:UnitTorusL2)‖
  inverse : ∀ x ∉ clip, (∀ i, t i x.1 - g*x.2 ≠ 0) →
    ∃ R : UnitTorusOperator, IsDomainInverse (A x) R ∧ X x = kernel16 R

namespace SpectralModel
variable {ν : Law} {N : ℝ} (d : SpectralModel Z ν N)

def eigen (x : Z × ℝ) (i : ℕ) := d.t i x.1 - d.g*x.2

theorem generator (x : Z × ℝ) (hx : x ∉ d.clip) (i : ℕ) :
    ‖torusFreeGenerator 1 ⟨d.v x.1 i, d.mem x.1 i⟩‖ ≤ 4*(|d.eigen x i| + Real.exp (6*N)) := by
  let f : UnitTorusDomain := ⟨d.v x.1 i, d.mem x.1 i⟩
  have h := d.kinetic x hx f
  have he : ‖d.A x f‖ = |d.eigen x i| := by
    unfold f
    rw [d.eig, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      (d.v x.1).orthonormal.norm_eq_one, mul_one]
    rfl
  rw [show ‖(f:UnitTorusL2)‖ = 1 from (d.v x.1).orthonormal.norm_eq_one i, mul_one] at h
  have hh := norm_sub_norm_le (torusFreeGenerator 1 f) (d.A x f)
  rw [norm_sub_rev, he] at hh
  change ‖torusFreeGenerator 1 f‖ ≤ _
  linarith only [hh,h,abs_nonneg (d.eigen x i),Real.exp_pos (6*N)]

theorem diagonal (x : Z × ℝ) (hx : x ∉ d.clip) (hne : ∀ i, d.eigen x i ≠ 0) :
    ∃ R : UnitTorusOperator, d.X x = kernel16 R ∧
      ∀ i, R (d.v x.1 i) = ((d.eigen x i : ℂ)⁻¹) • (d.v x.1 i) := by
  obtain ⟨R,hR,he⟩ := d.inverse x hx hne
  refine ⟨R,he,fun i => ?_⟩
  have h := hR.inverse_apply ⟨d.v x.1 i,d.mem x.1 i⟩
  rw [d.eig, map_smul] at h
  exact (eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.mpr (hne i))).mpr h

end SpectralModel
end Critical
