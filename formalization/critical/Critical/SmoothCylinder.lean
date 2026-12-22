import Critical.Cylinder
import Critical.SmoothTest

/-! Simultaneous smooth approximation for a pair of probability laws.
The Lipschitz bound is independent of the number of retained modes. -/
noncomputable section
namespace Critical.RealAxis
open MeasureTheory Filter Topology
open scoped ContDiff
set_option maxHeartbeats 850000

structure SmoothCylinder (g : Fourier → ℝ) : Prop extends Cylindrical g where
  smooth : ContDiff ℝ ∞ g

theorem Cylindrical.regularize {g : Fourier → ℝ} (h : Cylindrical g)
    {ε : ℝ} (he : 0 < ε) :
    ∃ k : Fourier → ℝ, SmoothCylinder k ∧ ∀ z, |g z - k z| ≤ ε := by
  obtain ⟨E,hE,P,hP,hg,J,hJ⟩ := h.decompose_fin
  letI : FiniteDimensional ℝ E := hE
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨f,hs,hb,hl,ha⟩ := smooth_test (fun z : E => g z)
    (fun z => h.bound _) (fun z w => h.lip _ _) he
  refine ⟨fun z => f (P z),⟨⟨fun z => hb _,fun z w => (hl _ _).trans (hP z w),
    J,fun z w heq => congrArg f (hJ z w heq)⟩,hs.comp P.contDiff⟩,?_⟩
  intro z
  simpa only [hg] using ha (P z)

private theorem test_integrable {g : Fourier → ℝ} (h : Cylindrical g) (μ : Law) :
    Integrable g (μ : Measure Fourier) :=
  (integrable_const (1:ℝ)).mono' h.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h.bound x)

private theorem displacement {g k : Fourier → ℝ} (hg : Cylindrical g) (hk : Cylindrical k)
    {ε : ℝ} (ha : ∀ z, |g z - k z| ≤ ε) (μ : Law) :
    |(∫ z, g z ∂(μ : Measure Fourier)) - ∫ z, k z ∂(μ : Measure Fourier)| ≤ ε := by
  rw [← integral_sub (test_integrable hg _) (test_integrable hk _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono ((test_integrable hg μ).sub (test_integrable hk μ)).norm
    (integrable_const ε) (fun z => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]; exact ha z
  · rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem smooth_pair (μ ν : Law) (f : Fourier → ℝ) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ 1) (hl : ∀ z w, |f z - f w| ≤ dist z w) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Fourier → ℝ, SmoothCylinder g ∧
      |(∫ z, f z ∂(μ : Measure Fourier)) - ∫ z, g z ∂(μ : Measure Fourier)| ≤ ε ∧
      |(∫ z, f z ∂(ν : Measure Fourier)) - ∫ z, g z ∂(ν : Measure Fourier)| ≤ ε := by
  obtain ⟨g,hg,hμ,hν⟩ := cylinder_pair μ ν f hf hb hl (half_pos he)
  obtain ⟨k,hk,ha⟩ := hg.regularize (half_pos he)
  have hc := displacement hg hk.toCylindrical ha
  exact ⟨k,hk,(abs_sub_le _ _ _).trans ((add_le_add hμ (hc μ)).trans_eq (add_halves ε)),
    (abs_sub_le _ _ _).trans ((add_le_add hν (hc ν)).trans_eq (add_halves ε))⟩

end Critical.RealAxis
