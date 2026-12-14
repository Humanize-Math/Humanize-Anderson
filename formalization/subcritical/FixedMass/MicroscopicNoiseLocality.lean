import FixedMass.LocalizedGaussianCoordinate
import FixedMass.RegionalPoissonGaussian
import PAM4D.PhysicalDiagram

/-! The actual continuous microscopic field on a closed region
depends on white-noise data in its mollifier enlargement. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ContinuousMap FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem torusProjection4_dist_le_norm (z : Coordinates 4) :
    dist (torusProjection4 1 z) 0 ≤ ‖z‖ := by
  rw [dist_zero_right, pi_norm_le_iff_of_nonempty]
  intro i
  exact (QuotientAddGroup.norm_mk_le_norm :
    ‖(z i : AddCircle (1 : ℝ))‖ ≤ ‖z i‖).trans (norm_le_pi_norm z i)

theorem UnitTorusMollifier.periodizedDilation_zero_of_far (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (x : UnitTorus) (hFar : ε * φ.radius < dist x 0) :
    torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x = 0 := by
  let ψ := realMollifierDilation4 ε φ.φ
  have hTerm (k : Grid 4) : ψ (torusRepresentative4 1 x + gridPoint 1 k) = 0 := by
    let z := torusRepresentative4 1 x + gridPoint 1 k
    have hz : torusProjection4 1 z = x := by
      rw [show z = torusRepresentative4 1 x + gridPoint 1 k from rfl, torusProjection4_add_grid,
        torusProjection4_representative]
    have hdz : dist x 0 ≤ ‖z‖ := by simpa only [hz] using torusProjection4_dist_le_norm z
    exact realMollifierDilation4_support hε φ.support z (hFar.trans_le hdz)
  change (∑' k : Grid 4, (ψ (torusRepresentative4 1 x + gridPoint 1 k) : ℂ)).re = 0
  simp [hTerm]

/-- Every microscopic observation in the smaller ball has an L²
white-noise test supported in the corresponding enlarged ball. -/
theorem UnitTorusMollifier.test_zero_outside_enlargedBall (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (z : UnitTorus) (R : ℝ) {x : UnitTorus}
    (hx : x ∈ Metric.closedBall z R) :
    ∀ᵐ y ∂(volume : Measure UnitTorus),
      y ∉ Metric.closedBall z (R + ε * φ.radius) → φ.test hε x y = 0 := by
  filter_upwards [microscopicNoiseTest_coe hε φ.radius_nonneg φ.smooth.continuous.measurable
      φ.support φ.bounded x] with y hy hFar
  change φ.test hε x y = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (x - y) at hy
  rw [hy]
  apply φ.periodizedDilation_zero_of_far hε
  have hdist : dist (x - y) 0 = dist x y := by simpa only [sub_self] using dist_sub_right x y y
  rw [hdist]
  rw [Metric.mem_closedBall] at hx hFar
  have htri := dist_triangle y x z
  rw [dist_comm y x] at htri
  linarith

abbrev RegionalNoiseSample (E : Set UnitTorus) := C(E, ℝ)

scoped instance regionalNoiseSampleMeasurable (E : Set UnitTorus) :
    MeasurableSpace (RegionalNoiseSample E) := borel _
scoped instance regionalNoiseSampleBorel (E : Set UnitTorus) :
    BorelSpace (RegionalNoiseSample E) := ⟨rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def UnitTorusMollifier.regionalSample (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε : ℝ)
    (E : Set UnitTorus) (sample : Ω) : RegionalNoiseSample E :=
  ⟨fun x ↦ (φ.sample W ε sample x).re,
    Complex.continuous_re.comp ((φ.sample W ε sample).continuous.comp continuous_subtype_val)⟩

private def regionalNoiseDenseEval (E : Set UnitTorus) [Nonempty E]
    (u : RegionalNoiseSample E) (i : ℕ) : ℝ :=
  u (TopologicalSpace.denseSeq E i)

private theorem regionalNoiseDenseEval_embedding (E : Set UnitTorus)
    [Nonempty E] [CompactSpace E] : MeasurableEmbedding (regionalNoiseDenseEval E) := by
  have hE : Measurable (regionalNoiseDenseEval E) :=
    measurable_pi_lambda _ fun i ↦
      (ContinuousMap.evalCLM ℝ (TopologicalSpace.denseSeq E i)).continuous.measurable
  have hInj : Injective (regionalNoiseDenseEval E) := fun f g h ↦
    ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq E).equalizer
      f.continuous g.continuous h)
  exact hE.measurableEmbedding hInj

theorem UnitTorusMollifier.measurable_regionalSample (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε : ℝ)
    (E : Set UnitTorus) [Nonempty E] [CompactSpace E] :
    Measurable (φ.regionalSample W ε E) := by
  apply (regionalNoiseDenseEval_embedding E).measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro i
  exact Complex.continuous_re.measurable.comp
    ((ContinuousMap.evalCLM ℂ ((TopologicalSpace.denseSeq E i).1)).continuous.measurable.comp
      (φ.measurable_sample W ε))

private theorem UnitTorusMollifier.regionalSample_eval_ae (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε)
    (E : Set UnitTorus) (x : E) :
    (fun sample ↦ φ.regionalSample W ε E sample x) =ᵐ[P] W.evaluate (φ.test hε x.1) := by
  filter_upwards [φ.sample_ae W hε x.1] with sample h
  exact (congrArg Complex.re h).trans (Complex.ofReal_re _)

/-- Reconstruct the continuous region sample measurably from the
countably many microscopic Gaussian probes at the dense points. -/
theorem UnitTorusMollifier.exists_regionalSample_from_dense_probes (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε)
    (E : Set UnitTorus) [Nonempty E] [CompactSpace E] :
    ∃ r : (ℕ → ℝ) → RegionalNoiseSample E, Measurable r ∧
      ∀ᵐ ω ∂P, r (fun i ↦ W.evaluate (φ.test hε (TopologicalSpace.denseSeq E i).1) ω) =
        φ.regionalSample W ε E ω := by
  obtain ⟨r, hr, hInv⟩ := (regionalNoiseDenseEval_embedding E).exists_measurable_extend
    (g := id) measurable_id (fun _ ↦ ⟨(0 : RegionalNoiseSample E)⟩)
  refine ⟨r,hr,?_⟩
  filter_upwards [ae_all_iff.2 (fun i : ℕ ↦
    φ.regionalSample_eval_ae W hε E (TopologicalSpace.denseSeq E i))] with ω hω
  exact (congrArg r (funext fun i ↦ (hω i).symm)).trans
    (congrFun hInv (φ.regionalSample W ε E ω))

/-- Continuous local samples in two balls are independent whenever
their microscopic mollifier enlargements are disjoint. -/
theorem UnitTorusMollifier.indepFun_regionalSample [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (z₁ z₂ : UnitTorus) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hDis : Disjoint (Metric.closedBall z₁ (R₁ + ε * φ.radius))
      (Metric.closedBall z₂ (R₂ + ε * φ.radius))) :
    IndepFun (φ.regionalSample W ε (Metric.closedBall z₁ R₁))
      (φ.regionalSample W ε (Metric.closedBall z₂ R₂)) P := by
  let E₁ := Metric.closedBall z₁ R₁
  let E₂ := Metric.closedBall z₂ R₂
  letI : Nonempty E₁ := ⟨⟨z₁, Metric.mem_closedBall_self hR₁⟩⟩
  letI : Nonempty E₂ := ⟨⟨z₂, Metric.mem_closedBall_self hR₂⟩⟩
  letI : CompactSpace E₁ := isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  letI : CompactSpace E₂ := isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let x₁ := TopologicalSpace.denseSeq E₁
  let x₂ := TopologicalSpace.denseSeq E₂
  let e₁ := regionalNoiseDenseEval E₁
  let e₂ := regionalNoiseDenseEval E₂
  have he₁ : MeasurableEmbedding e₁ := regionalNoiseDenseEval_embedding E₁
  have he₂ : MeasurableEmbedding e₂ := regionalNoiseDenseEval_embedding E₂
  have h := whiteNoise_disjoint_region_data W (fun i ↦ φ.test hε (x₁ i).1)
    (fun i ↦ φ.test hε (x₂ i).1) hDis
    (fun i ↦ φ.test_zero_outside_enlargedBall hε z₁ R₁ (x₁ i).2)
    (fun i ↦ φ.test_zero_outside_enlargedBall hε z₂ R₂ (x₂ i).2)
  have h₁ : (fun sample i ↦ W.evaluate (φ.test hε (x₁ i).1) sample) =ᵐ[P]
      e₁ ∘ φ.regionalSample W ε E₁ := by
    filter_upwards [ae_all_iff.2 (fun i : ℕ ↦ φ.regionalSample_eval_ae W hε E₁ (x₁ i))] with
      sample hs
    exact funext fun i ↦ (hs i).symm
  have h₂ : (fun sample i ↦ W.evaluate (φ.test hε (x₂ i).1) sample) =ᵐ[P]
      e₂ ∘ φ.regionalSample W ε E₂ := by
    filter_upwards [ae_all_iff.2 (fun i : ℕ ↦ φ.regionalSample_eval_ae W hε E₂ (x₂ i))] with
      sample hs
    exact funext fun i ↦ (hs i).symm
  obtain ⟨r₁, hr₁, hr₁inv⟩ := he₁.exists_measurable_extend
    (g := id) measurable_id (fun _ ↦ ⟨(0 : RegionalNoiseSample E₁)⟩)
  obtain ⟨r₂, hr₂, hr₂inv⟩ := he₂.exists_measurable_extend
    (g := id) measurable_id (fun _ ↦ ⟨(0 : RegionalNoiseSample E₂)⟩)
  have h' := (h.congr h₁ h₂).comp hr₁ hr₂
  rwa [← Function.comp_assoc, ← Function.comp_assoc, hr₁inv, hr₂inv, id_comp, id_comp] at h'

end FixedMass
