import FixedMass.CoreStripVarianceMGF

/-! The core and strip bound on the actual laws uses almost-sure bounds.
Choosing bounded representatives preserves the means, variances, moments
and independence in the finite decomposition. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def boundedRealRepresentative (b : ℝ) (x : ℝ) := if |x| ≤ b then x else 0

private theorem measurable_boundedRealRepresentative (b : ℝ) :
    Measurable (boundedRealRepresentative b) :=
  measurable_id.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const

private theorem abs_boundedRealRepresentative_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    |boundedRealRepresentative b x| ≤ b := by
  by_cases h : |x| ≤ b
  · simpa only [boundedRealRepresentative,if_pos h] using h
  · simpa only [boundedRealRepresentative,if_neg h,abs_zero] using hb

private theorem boundedRealRepresentative_eq_ae {b : ℝ} {f : Ω → ℝ}
    (h : ∀ᵐ p ∂μ, |f p| ≤ b) : boundedRealRepresentative b ∘ f =ᵐ[μ] f := by
  filter_upwards [h] with p hp
  simp only [comp_apply,boundedRealRepresentative,if_pos hp]

private theorem variance_eq_of_ae_eq {f g : Ω → ℝ} (h : f =ᵐ[μ] g) :
    variance f μ = variance g μ := by
  rw [variance,variance,evariance,evariance,integral_congr_ae h]
  congr 1
  exact lintegral_congr_ae (h.mono fun p hp ↦ by dsimp only; rw [hp])

variable [IsProbabilityMeasure μ]

theorem log_mgf_core_strip_decomposition_le_ae
    {I C : Type*} [Fintype I] [Fintype C] [Nonempty C] {J : C → Type*} [∀ c, Fintype (J c)]
    (X : I → Ω → ℝ) (Y : ∀ c, J c → Ω → ℝ) (E : Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ c j, Measurable (Y c j)) (hE : Measurable E)
    (hIndX : iIndepFun X μ) (hIndY : ∀ c, iIndepFun (Y c) μ)
    (MX : I → ℝ) (MY : ∀ c, J c → ℝ) (ME : ℝ)
    (hMX₀ : ∀ i, 0 ≤ MX i) (hMY₀ : ∀ c j, 0 ≤ MY c j) (hME₀ : 0 ≤ ME)
    (hMX : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ MX i)
    (hMY : ∀ c j, ∀ᵐ ω ∂μ, |Y c j ω| ≤ MY c j)
    (hME : ∀ᵐ ω ∂μ, |E ω| ≤ ME)
    (hMeanX : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hMeanY : ∀ c j, (∫ ω, Y c j ω ∂μ) = 0) (hMeanE : (∫ ω, E ω ∂μ) = 0)
    (u : ℝ) {h δ : ℝ} (hh : 2 < h)
    (hTiltX : ∀ i, |(1 - 2 / h)⁻¹ * u| * MX i ≤ δ)
    (hTiltY : ∀ c j, |((Fintype.card C : ℝ) * (h * u))| * MY c j ≤ δ)
    (hTiltE : |h * u| * ME ≤ δ) :
    let T (ω : Ω) := ∑ i, X i ω
    let B (ω : Ω) := ∑ c, ∑ j, Y c j ω
    Real.log (mgf (fun ω ↦ T ω + B ω + E ω) μ u) ≤
      u ^ 2 / 2 * Real.exp δ * ((1 - 2 / h)⁻¹ * variance T μ +
        ((Fintype.card C : ℝ) * h) * (∑ c, ∑ j, ∫ ω, Y c j ω ^ 2 ∂μ) +
        h * ME ^ 2) := by
  intro T B
  let X' (i : I) := boundedRealRepresentative (MX i) ∘ X i
  let Y' (c : C) (j : J c) := boundedRealRepresentative (MY c j) ∘ Y c j
  let E' := boundedRealRepresentative ME ∘ E
  have hX' (i : I) : X' i =ᵐ[μ] X i := boundedRealRepresentative_eq_ae (hMX i)
  have hY' (c : C) (j : J c) : Y' c j =ᵐ[μ] Y c j := boundedRealRepresentative_eq_ae (hMY c j)
  have hE' : E' =ᵐ[μ] E := boundedRealRepresentative_eq_ae hME
  have hMeasX' (i : I) : Measurable (X' i) := (measurable_boundedRealRepresentative _).comp (hX i)
  have hMeasY' (c : C) (j : J c) : Measurable (Y' c j) :=
    (measurable_boundedRealRepresentative _).comp (hY c j)
  have hMeasE' : Measurable E' := (measurable_boundedRealRepresentative _).comp hE
  have hIndX' : iIndepFun X' μ := hIndX.comp _ (fun i ↦ measurable_boundedRealRepresentative (MX i))
  have hIndY' (c : C) : iIndepFun (Y' c) μ :=
    (hIndY c).comp _ (fun j ↦ measurable_boundedRealRepresentative (MY c j))
  have hBound := log_mgf_core_strip_decomposition_le X' Y' E' hMeasX' hMeasY' hMeasE'
    hIndX' hIndY' MX MY ME
    (fun i p ↦ abs_boundedRealRepresentative_le (hMX₀ i) (X i p))
    (fun c j p ↦ abs_boundedRealRepresentative_le (hMY₀ c j) (Y c j p))
    (fun p ↦ abs_boundedRealRepresentative_le hME₀ (E p))
    (fun i ↦ (integral_congr_ae (hX' i)).trans (hMeanX i))
    (fun c j ↦ (integral_congr_ae (hY' c j)).trans (hMeanY c j))
    ((integral_congr_ae hE').trans hMeanE) u hh hTiltX hTiltY hTiltE
  let T' (ω : Ω) := ∑ i, X' i ω
  let B' (ω : Ω) := ∑ c, ∑ j, Y' c j ω
  have hT : T' =ᵐ[μ] T := by
    filter_upwards [ae_all_iff.2 hX'] with ω hω
    exact Finset.sum_congr rfl fun i _ ↦ hω i
  have hB : B' =ᵐ[μ] B := by
    filter_upwards [ae_all_iff.2 fun c ↦ ae_all_iff.2 (hY' c)] with ω hω
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl (fun j _ ↦ hω c j)
  have hAll : (fun ω ↦ T' ω + B' ω + E' ω) =ᵐ[μ] fun ω ↦ T ω + B ω + E ω := by
    filter_upwards [hT,hB,hE'] with ω h1 h2 h3
    rw [h1,h2,h3]
  have hSq (c : C) (j : J c) :
      (∫ ω, Y' c j ω ^ 2 ∂μ) = ∫ ω, Y c j ω ^ 2 ∂μ :=
    integral_congr_ae ((hY' c j).mono fun _ he ↦ by dsimp only; rw [he])
  change Real.log (mgf (fun ω ↦ T' ω + B' ω + E' ω) μ u) ≤
    u ^ 2 / 2 * Real.exp δ * ((1 - 2 / h)⁻¹ * variance T' μ +
      ((Fintype.card C : ℝ) * h) * (∑ c, ∑ j, ∫ ω, Y' c j ω ^ 2 ∂μ) + h * ME ^ 2) at hBound
  simpa only [mgf_congr hAll,variance_eq_of_ae_eq hT,hSq] using hBound

end FixedMass
