import FixedMass.RareMarkedGramPhysicalProbe
import FixedMass.PhysicalMarkedMeanProjectionBoundPair

/-! The projected physical marked mean and the centered marked
fluctuations determine the selected Gram limit on the same probes. -/

open Filter Function MeasureTheory PAM4D
open scoped ComplexConjugate ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedPhysicalGramLimitUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedProbePair (d : RareRayleighScales)
    {α : ℝ} (hα : 0 < α) (j n : ℕ) (J : UnitTorusOperator) (f k : EuclideanRealL2) : ℂ :=
  let S := torusFourierHeat (L := 1) (α*d.τ j n) (mul_nonneg hα.le (d.hτ₀ j n).le)
  kernelPair J (S (d.markedUnitProbe n f)) (S (d.markedUnitProbe n k))

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 3500 in
theorem physicalMarkedProbe_expected_pair_error (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {α M : ℝ} (hα : 0 < α) (j n : ℕ)
    (J : Ω → UnitTorusOperator) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hM : 0 ≤ M) (hBound : ∀ ω, ‖J ω‖ ≤ M) (f k : EuclideanRealL2) :
    let t := α*d.τ j n
    let ht := mul_pos hα (d.hτ₀ j n)
    let S := torusFourierHeat (L := 1) t ht.le
    let e := torusOperatorMode 1 (0:Grid 4)
    let c := ∫ ω,kernelPair (J ω) e e ∂P
    let F (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (J ω) z ∂P
    let E := ∫ y : UnitTorus,uvScaledRelativeWeight (Real.sqrt (d.τ j n)) 8 y*
      ‖F (0,y)-c*(compactTorusHeat4 1 (t+t) y:ℝ)‖
    (∀ a z, F (a+z.1,a+z.2) = F z) →
    ‖(∫ ω,(d.physicalMarkedProbePair hα j n (J ω) f k).re ∂P) -
        c.re*⟪d.centeredMarkedSmoothing hα j n f,d.centeredMarkedSmoothing hα j n k⟫_ℝ‖ ≤ |E| * ‖f‖*‖k‖ := by
  intro t ht S e c F E hSta
  let v := d.markedUnitProbe n f
  let u := d.markedUnitProbe n k
  have hI : Integrable (fun ω => d.physicalMarkedProbePair hα j n (J ω) f k) P := by
    refine (integrable_const (‖S v‖*M*‖S u‖)).mono' (measurable_kernelPair hJ (S v) (S u)).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    exact (kernelPair_norm_le (J ω) (S v) (S u)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBound ω) (norm_nonneg _)) (norm_nonneg _))
  have hE := norm_integral_markedMean_pair_sub_zeroMode_le P (Real.sqrt_pos.mpr (d.hτ₀ j n))
    ht J hJ hM hBound u v hSta
  change ‖(∫ ω,d.physicalMarkedProbePair hα j n (J ω) f k ∂P)-c*⟪S v,S u⟫_ℂ‖ ≤ E*‖v‖*‖u‖ at hE
  have hInner : ⟪S v,S u⟫_ℂ =
      (⟪d.centeredMarkedSmoothing hα j n f,d.centeredMarkedSmoothing hα j n k⟫_ℝ : ℂ) := by
    simpa only [v,u,S,t,terminalSmoothing_eq_torusFourierHeat] using d.markedUnitProbe_smoothing_inner hα j n f k
  rw [hInner] at hE
  have hReInt : (∫ ω,(d.physicalMarkedProbePair hα j n (J ω) f k).re ∂P) =
      (∫ ω,d.physicalMarkedProbePair hα j n (J ω) f k ∂P).re := integral_re hI
  have hReal := Complex.abs_re_le_norm ((∫ ω,d.physicalMarkedProbePair hα j n (J ω) f k ∂P) -
    c*(⟪d.centeredMarkedSmoothing hα j n f,d.centeredMarkedSmoothing hα j n k⟫_ℝ : ℂ))
  rw [Complex.sub_re,← hReInt,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hReal
  rw [Real.norm_eq_abs]
  refine (hReal.trans hE).trans ?_
  calc
    _ ≤ |E| * ‖v‖*‖u‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (d.markedUnitProbe_norm_le n f) (abs_nonneg _))
      (d.markedUnitProbe_norm_le n k) (norm_nonneg _) (by positivity)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem tendsto_centeredMarkedGram_of_physical_projected_mean (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {Ξ : ℕ → ℕ → Type*} [∀ j n, MeasurableSpace (Ξ j n)]
    (P : ∀ j n, Measure (Ξ j n)) [∀ j n, IsProbabilityMeasure (P j n)]
    {m δ α μ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (ω j n)) v⟫_ℂ).re)
    (J : ∀ j n, Ξ j n → UnitTorusOperator) (s : ∀ j n, Ξ j n)
    (hJ : ∀ j n f, Measurable (fun w => J j n w f))
    (M : ℕ → ℕ → ℝ) (hM : ∀ j n, 0 ≤ M j n) (hBound : ∀ j n w, ‖J j n w‖ ≤ M j n)
    (hSample : ∀ j n, J j n (s j n) =
      effectiveMarked (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) ((U j n).operator (ω j n)))
    (probe : ℕ → EuclideanRealL2) (hProbe : DenseRange probe) :
    let t (j n : ℕ) := α*d.τ j n
    let ht (j n : ℕ) := mul_pos hα (d.hτ₀ j n)
    let e := torusOperatorMode 1 (0:Grid 4)
    let c (j n : ℕ) := ∫ w,kernelPair (J j n w) e e ∂P j n
    let F (j n : ℕ) (z : UnitTorus × UnitTorus) :=
      ∫ w,physicalHeatSmoothedKernel (ht j n) (J j n w) z ∂P j n
    let E (j n : ℕ) := ∫ y : UnitTorus,uvScaledRelativeWeight (Real.sqrt (d.τ j n)) 8 y*
      ‖F j n (0,y)-c j n*(compactTorusHeat4 1 (t j n+t j n) y:ℝ)‖
    let X (j n : ℕ) (f k : EuclideanRealL2) (w : Ξ j n) := (d.physicalMarkedProbePair hα j n (J j n w) f k).re
    (∀ j n a z, F j n (a+z.1,a+z.2) = F j n z) →
    (∀ i l, Tendsto (fun p : ℕ × ℕ => X p.1 p.2 (probe i) (probe l) (s p.1 p.2) -
      (∫ w,X p.1 p.2 (probe i) (probe l) w ∂P p.1 p.2)) rareIteratedLimit (𝓝 0)) →
    Tendsto (fun p : ℕ × ℕ => (c p.1 p.2).re) rareIteratedLimit (𝓝 μ) →
    Tendsto (fun p : ℕ × ℕ => E p.1 p.2) rareIteratedLimit (𝓝 0) →
    ∀ f k : EuclideanRealL2,
      Tendsto (fun p => ⟪f,d.centeredMarkedGram hm hα (fun j n => (U j n).operator (ω j n)) p k⟫_ℝ)
        rareIteratedLimit (𝓝 (μ*⟪f,k⟫_ℝ)) := by
  intro t ht e c F E X hSta hFluct hScalar hProj
  apply d.tendsto_centeredMarkedGram_of_dense hm hδ hα U ω hGap probe hProbe μ
  intro i l
  let f := probe i
  let k := probe l
  let X' (p : ℕ × ℕ) := X p.1 p.2 f k (s p.1 p.2)
  let M' (p : ℕ × ℕ) := ∫ w,X p.1 p.2 f k w ∂P p.1 p.2
  let C' (p : ℕ × ℕ) := (c p.1 p.2).re
  have hMean : Tendsto (fun p : ℕ × ℕ => M' p-C' p*
      ⟪d.centeredMarkedSmoothing hα p.1 p.2 f,d.centeredMarkedSmoothing hα p.1 p.2 k⟫_ℝ)
      rareIteratedLimit (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hAbs : Tendsto (fun p : ℕ × ℕ => |E p.1 p.2|) rareIteratedLimit (𝓝 0) := by
      simpa only [abs_zero,Function.comp_def] using (continuous_abs.continuousAt.tendsto.comp hProj)
    have hLim : Tendsto (fun p : ℕ × ℕ => |E p.1 p.2| * ‖f‖*‖k‖) rareIteratedLimit (𝓝 0) := by
      simpa only [zero_mul] using ((hAbs.mul_const ‖f‖).mul_const ‖k‖)
    exact squeeze_zero' (.of_forall fun p => norm_nonneg _) (.of_forall fun p =>
      d.physicalMarkedProbe_expected_pair_error (P p.1 p.2) hα p.1 p.2 (J p.1 p.2)
        (hJ p.1 p.2) (hM p.1 p.2) (hBound p.1 p.2) f k (hSta p.1 p.2)) hLim
  have hLim := d.tendsto_marked_pairing_of_projected_mean hα f k X' M' C' hScalar (hFluct i l) hMean
  refine hLim.congr' (.of_forall fun p => ?_)
  have hPair := congrArg (fun A => (d.physicalMarkedProbePair hα p.1 p.2 A f k).re) (hSample p.1 p.2)
  have hGram := (d.centeredMarkedGram_eq_physical_pair hm hα
    (fun j n => (U j n).operator (ω j n)) p.1 p.2 f k).symm
  rw [terminalSmoothing_eq_torusFourierHeat] at hGram
  exact hPair.trans hGram

end RareRayleighScales
end FixedMass
