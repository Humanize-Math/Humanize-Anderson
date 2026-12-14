import FixedMass.PhysicalNonlinearTensorSelectedEnvelope

/-! The selected limit uses the uncentered effective potential.
Its expectation is added to the vanishing part of the tensor error. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace FixedMass

theorem eventually_measure_rareWeighted_uncentered_tail
    {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (L η : I → ℝ)
    (X Y : ∀ i, Ω i → ℝ) (e : I → ℝ) (C J : ℝ) (p : ℕ)
    (he : Tendsto e l (𝓝 0)) (hMean : Tendsto (fun i ↦ ∫ ω,X i ω ∂μ i) l (𝓝 0))
    (hTail : ∀ᶠ i in l, μ i {ω | C*(η i)^2*(1+|Real.log (η i)|)^p+e i <
      |centeredKernelStatistic (μ i) (X i) ω-Y i ω|} ≤ ENNReal.ofReal (Real.exp (-(J*L i)))) :
    ∃ e' : I → ℝ, Tendsto e' l (𝓝 0) ∧ ∀ᶠ i in l, μ i {ω |
      C*(η i)^2*(1+|Real.log (η i)|)^p+e' i < ‖X i ω-Y i ω‖} ≤
      ENNReal.ofReal (Real.exp (-(J*L i))) := by
  let e' (i : I) := e i+|∫ ω,X i ω ∂μ i|
  have he' : Tendsto e' l (𝓝 0) := by
    simpa only [e',abs_zero,add_zero] using he.add hMean.abs
  refine ⟨e',he',hTail.mono fun i hi ↦ (measure_mono ?_).trans hi⟩
  intro ω hω
  have hEq : X i ω-Y i ω =
      (centeredKernelStatistic (μ i) (X i) ω-Y i ω)+(∫ z,X i z ∂μ i) := by
    dsimp only [centeredKernelStatistic]
    ring
  change C*(η i)^2*(1+|Real.log (η i)|)^p+e' i < ‖X i ω-Y i ω‖ at hω
  rw [hEq,Real.norm_eq_abs] at hω
  have h₀ := hω.trans_le (abs_add_le _ _)
  change C*(η i)^2*(1+|Real.log (η i)|)^p+e i <
    |centeredKernelStatistic (μ i) (X i) ω-Y i ω|
  dsimp only [e'] at h₀
  linarith only [h₀]

theorem tendsto_physicalRareTensor_mean_zero_of_band
    {I : Type*} {l : Filter I} (r b m : I → ℝ) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun i ↦ b i/r i) l (𝓝 a))
    (d : I → ℝ) (hd : Tendsto d l (𝓝 0))
    (hBounds : ∀ᶠ i in l, |m i| ≤ B*(r i/b i)^2*d i) :
    Tendsto m l (𝓝 0) := by
  have hInv : Tendsto (fun i ↦ r i/b i) l (𝓝 a⁻¹) := by
    refine (hRatio.inv₀ ha.ne').congr fun i ↦ ?_
    exact inv_div _ _
  have hUpper := ((hInv.pow 2).const_mul B).mul hd
  rw [mul_zero] at hUpper
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (hBounds.mono fun _ hi ↦ by rwa [Real.norm_eq_abs]) hUpper

end FixedMass
