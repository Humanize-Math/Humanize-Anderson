import PAM4D.AngledHeatPath
import PAM4D.ChainDiagram
import PAM4D.UltravioletKernels
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace PAM4D

theorem torusProjection4_neg (L : ℝ) (x : Coordinates 4) :
    torusProjection4 L (-x) = -torusProjection4 L x := by
  funext i
  exact AddCircle.coe_neg L

theorem torusProjection4_add_grid (L : ℝ) (x : Coordinates 4) (k : Grid 4) :
    torusProjection4 L (x + gridPoint L k) = torusProjection4 L x := by
  funext i
  change ((x i + L * (k i : ℝ) : ℝ) : AddCircle L) = (x i : AddCircle L)
  rw [AddCircle.coe_add]
  have h : ((L * (k i : ℝ) : ℝ) : AddCircle L) = 0 := by
    apply (AddCircle.coe_eq_zero_iff L).2
    exact ⟨k i, by rw [zsmul_eq_mul, mul_comm]⟩
  rw [h, add_zero]

theorem torusProjection4_dist_le_lift (L : ℝ) (x : Coordinates 4) :
    dist (torusProjection4 L x) 0 ≤ Real.sqrt (squareSum x) := by
  rw [dist_zero_right, pi_norm_le_iff_of_nonempty]
  intro i
  calc
    ‖torusProjection4 L x i‖ ≤ ‖x i‖ := QuotientAddGroup.norm_mk_le_norm
    _ ≤ Real.sqrt (squareSum x) := by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

/-- The intrinsic torus distance is bounded by the length of every lift. -/
theorem compactTorusHeatWeight_dominates_metric (L : ℝ) [Fact (0 < L)] (P : ℕ)
    (x : PAMTorus L) :
    ENNReal.ofReal ((1 + dist x 0) ^ P) ≤ compactTorusHeatWeight L 1 P x := by
  unfold compactTorusHeatWeight periodHeatWeight
  apply le_iInf
  intro k
  have h := torusProjection4_dist_le_lift L (torusRepresentative4 L x + gridPoint L k)
  rw [torusProjection4_add_grid, torusProjection4_representative] at h
  apply ENNReal.ofReal_le_ofReal
  unfold heatWeight
  rw [div_one]
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left h 1) P

theorem compactTorusComplexHeat4_neg (L : ℝ) [Fact (0 < L)] (t : ℂ) (x : PAMTorus L) :
    compactTorusComplexHeat4 L t (-x) = compactTorusComplexHeat4 L t x := by
  let y := torusRepresentative4 L x
  have hy : torusProjection4 L y = x := torusProjection4_representative L x
  rw [← hy, ← torusProjection4_neg, compactTorusComplexHeat4_projection,
    compactTorusComplexHeat4_projection, periodComplexHeat4_neg]

theorem compactTorusHeat4_neg (L : ℝ) [Fact (0 < L)] (t : ℝ) (x : PAMTorus L) :
    compactTorusHeat4 L t (-x) = compactTorusHeat4 L t x := by
  have h := compactTorusComplexHeat4_neg L (t : ℂ) x
  unfold compactTorusComplexHeat4 at h
  simp_rw [periodComplexHeat4_ofReal] at h
  exact Complex.ofReal_injective h

theorem angledHeatPath4_neg (L : ℝ) [Fact (0 < L)] (u m : ℂ) (s : ℝ) (x : PAMTorus L) :
    angledHeatPath4 L u m s (-x) = angledHeatPath4 L u m s x := by
  unfold angledHeatPath4 angledHeatPathIntegrand4 angledTorusHeat4
  simp_rw [compactTorusComplexHeat4_neg]

theorem angledHeatPath4_measurable (L : ℝ) [Fact (0 < L)] {u : ℂ} (hu : ‖u‖ = 1)
    (huRe : 0 < u.re) (m : ℂ) (s : ℝ) : Measurable (angledHeatPath4 L u m s) := by
  have hm : StronglyMeasurable (Function.uncurry (angledHeatPathIntegrand4 L u m)) :=
    (angledHeatPathIntegrand4_joint_measurable L hu huRe m).stronglyMeasurable
  exact (hm.integral_prod_left' (μ := volume.restrict (Ioc 0 s))).measurable

private theorem compact_support_radius {f : Coordinates 4 → ℂ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < ‖x‖ → f x = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Coordinates 4)).mp hf.isBounded
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x hx
  by_contra hn
  have h := hR (subset_closure hn : x ∈ tsupport f)
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact not_le_of_gt hx (h.trans (le_max_left _ _))

theorem periodizedMollifierCorrelation_measurable {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {φ : Coordinates 4 → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Measurable (torusPeriodizedMollifier L (mollifierCorrelation4 φ)) := by
  obtain ⟨hf, hcf⟩ := mollifierCorrelation4_continuous_compact hφ hc
  obtain ⟨R, hR, hSupp⟩ := compact_support_radius hcf
  exact torusPeriodizedMollifier_measurable hL hR hf.measurable hSupp

theorem periodizedMollifierCorrelation_covariance {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {φ : Coordinates 4 → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (x z : PAMTorus L) :
    (∫ y, torusPeriodizedMollifier L φ (x - y) * torusPeriodizedMollifier L φ (z - y)) =
      torusPeriodizedMollifier L (mollifierCorrelation4 φ) (x - z) := by
  obtain ⟨R, hR, hSupp⟩ := compact_support_radius hc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hφ
  have hcn : HasCompactSupport (fun y => φ (-y)) := hc.comp_homeomorph (Homeomorph.neg _)
  exact torusPeriodizedMollifier_covariance hL hR φ hφ.measurable
    ((hφ.comp continuous_neg).integrable_of_hasCompactSupport hcn) hSupp hB x z

theorem periodizedMollifierCorrelation_neg {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {φ : Coordinates 4 → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (x : PAMTorus L) :
    torusPeriodizedMollifier L (mollifierCorrelation4 φ) (-x) =
      torusPeriodizedMollifier L (mollifierCorrelation4 φ) x := by
  conv_lhs => rw [← zero_sub x, ← periodizedMollifierCorrelation_covariance hL hφ hc]
  conv_rhs => rw [← sub_zero x, ← periodizedMollifierCorrelation_covariance hL hφ hc]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

/-- The spatial covariance appearing in the Wick expansion of real white-noise tests. -/
def physicalUVCovariance4 (L : ℝ) [Fact (0 < L)] (φ : Coordinates 4 → ℝ) : PAMTorus L → ℂ :=
  torusPeriodizedMollifier L (mollifierCorrelation4 (fun v => (φ v : ℂ)))

theorem physicalUVCovariance4_eq_integral {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (x z : PAMTorus L) :
    physicalUVCovariance4 L φ (x - z) =
      ((∫ y, torusRealMollifier L φ (x - y) * torusRealMollifier L φ (z - y) : ℝ) : ℂ) := by
  have hc' : HasCompactSupport (fun v => (φ v : ℂ)) := hc.comp_left Complex.ofReal_zero
  have hφ' : Continuous (fun v => (φ v : ℂ)) := Complex.continuous_ofReal.comp hφ
  rw [physicalUVCovariance4, ← periodizedMollifierCorrelation_covariance hL hφ' hc']
  simp_rw [← torusRealMollifier_cast, ← Complex.ofReal_mul, integral_complex_ofReal]

theorem angledHeatPath4_compact_weighted (P : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u : ℂ}, ‖u‖ = 1 → κ ≤ u.re →
      ∀ m : ℂ, 0 ≤ (m * u).re →
      (∫⁻ x, compactTorusHeatWeight L 1 P x * ‖angledHeatPath4 L u m 1 x‖ₑ) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hbound⟩ := angledHeatPath4_unit_weighted P hκ
  refine ⟨C, hC, ?_⟩
  intro L hL u hu hku m hm
  rw [← (torusProjection4_measurePreserving L).lintegral_comp
    ((compactTorusHeatWeight_measurable L 1 P).mul
      (angledHeatPath4_measurable L hu (hκ.trans_le hku) m 1).enorm)]
  simp_rw [compactTorusHeatWeight_projection]
  exact hbound hu hku m hm

theorem compactTorusHeat4_compact_weighted (P : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L : ℝ} [Fact (0 < L)] {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (∫⁻ x, compactTorusHeatWeight L 1 P x * ‖(compactTorusHeat4 L δ x : ℂ)‖ₑ) ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC, hbound⟩ := periodHeat4_weight_moment P
  refine ⟨C * 2 ^ P, by positivity, ?_⟩
  intro L hL δ hδ hδ₁
  have hm : Measurable (fun x => (compactTorusHeat4 L δ x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L δ)
  rw [← (torusProjection4_measurePreserving L).lintegral_comp
    ((compactTorusHeatWeight_measurable L 1 P).mul hm.enorm)]
  simp_rw [compactTorusHeatWeight_projection, compactTorusHeat4_projection,
    ← ofReal_norm_eq_enorm, Complex.norm_real, periodHeat4Real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ ∫⁻ x in periodCell L, periodHeatWeight L 1 P x * periodHeat4 L δ x :=
      lintegral_mono fun x => mul_le_mul_left' ENNReal.ofReal_toReal_le _
    _ ≤ ENNReal.ofReal (C * (1 + Real.sqrt δ / 1) ^ P) := hbound hL.out zero_lt_one hδ
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hsqrt : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ₁
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) P) hC

/-- The unit ultraviolet propagator, exterior heat leaf, and Wick covariance. -/
def physicalUVDiagramKernel4 (L : ℝ) [Fact (0 < L)] (u m : ℂ) (δ : ℝ)
    (φ : Coordinates 4 → ℝ) : UVDiagramEdge → PAMTorus L → ℂ
  | .propagator => angledHeatPath4 L u m 1
  | .heat => fun x => (compactTorusHeat4 L δ x : ℂ)
  | .covariance => physicalUVCovariance4 L φ

@[simp] theorem physicalUVDiagramKernel4_propagator_one (L : ℝ) [Fact (0 < L)]
    (m : ℂ) (δ : ℝ) (φ : Coordinates 4 → ℝ) (x : PAMTorus L) :
    physicalUVDiagramKernel4 L 1 m δ φ .propagator x = heatPath4 L m 1 x :=
  angledHeatPath4_one L m 1 x

theorem physicalUVDiagramKernel4_neg {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) (u m : ℂ)
    (δ : ℝ) {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (e : UVDiagramEdge) (x : PAMTorus L) :
    physicalUVDiagramKernel4 L u m δ φ e (-x) = physicalUVDiagramKernel4 L u m δ φ e x := by
  cases e
  · exact angledHeatPath4_neg L u m 1 x
  · exact congrArg Complex.ofReal (compactTorusHeat4_neg L δ x)
  · exact periodizedMollifierCorrelation_neg hL (Complex.continuous_ofReal.comp hφ)
      (hc.comp_left Complex.ofReal_zero) x

theorem physicalUVDiagramKernel4_measurable {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (δ : ℝ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (e : UVDiagramEdge) :
    Measurable (physicalUVDiagramKernel4 L u m δ φ e) := by
  cases e
  · exact angledHeatPath4_measurable L hu huRe m 1
  · exact Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L δ)
  · exact periodizedMollifierCorrelation_measurable hL (Complex.continuous_ofReal.comp hφ)
      (hc.comp_left Complex.ofReal_zero)

/-- One finite constant controls all edge integrals and the covariance supremum,
    uniformly in the torus period and the positive unit-sector heat path. -/
theorem physicalUVDiagramKernel4_bounds (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ≥0, ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      (∀ e : UVDiagramEdge, (∫⁻ y,
        ENNReal.ofReal ((1 + dist y 0) ^ (P : ℝ)) *
          ENNReal.ofReal ‖physicalUVDiagramKernel4 L u m δ φ e y‖) ≤ (C : ℝ≥0∞)) ∧
      (∀ y, ‖physicalUVDiagramKernel4 L u m δ φ .covariance y‖ ≤ (C : ℝ)) := by
  obtain ⟨Cg, hCg, hg⟩ := angledHeatPath4_compact_weighted P hκ
  obtain ⟨Ch, hCh, hh⟩ := compactTorusHeat4_compact_weighted P
  have hφ' : Continuous (fun v => (φ v : ℂ)) := Complex.continuous_ofReal.comp hφ
  have hc' : HasCompactSupport (fun v => (φ v : ℂ)) := hc.comp_left Complex.ofReal_zero
  obtain ⟨B, Cc, hB, hCc, hcov⟩ := periodizedMollifierCorrelation_unit_bounds hφ' hc' P
  let C : ℝ≥0 := ⟨max Cg (max Ch (max B Cc.toReal)), hCg.trans (le_max_left _ _)⟩
  have hCgC : Cg ≤ (C : ℝ) := le_max_left _ _
  have hChC : Ch ≤ (C : ℝ) := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B ≤ (C : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCcC : Cc.toReal ≤ (C : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, ?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁
  obtain ⟨hSup, hInt⟩ := hcov hL₁
  refine ⟨fun e => ?_, fun y => (hSup y).trans hBC⟩
  calc
    _ ≤ ∫⁻ y, compactTorusHeatWeight L 1 P y * ‖physicalUVDiagramKernel4 L u m δ φ e y‖ₑ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal ((1 + dist y 0) ^ (P : ℝ)) *
        ENNReal.ofReal ‖physicalUVDiagramKernel4 L u m δ φ e y‖ ≤
          compactTorusHeatWeight L 1 P y * ‖physicalUVDiagramKernel4 L u m δ φ e y‖ₑ
      rw [Real.rpow_natCast, ofReal_norm_eq_enorm]
      exact mul_le_mul_right' (compactTorusHeatWeight_dominates_metric L P y) _
    _ ≤ (C : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      cases e
      · exact (hg hu hku m hm).trans (ENNReal.ofReal_le_ofReal hCgC)
      · exact (hh hδ hδ₁).trans (ENNReal.ofReal_le_ofReal hChC)
      · exact hInt.trans ((ENNReal.ofReal_toReal hCc.ne).ge.trans (ENNReal.ofReal_le_ofReal hCcC))

/-- Uniform bound for each connected Wick diagram of physical unit-scale chains. -/
theorem physicalUnitChainWickDiagram_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ≥0, ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {K : Type*} [Fintype K] [DecidableEq K] (ℓ : K → ℕ) [LinearOrder (UVChainInsertion ℓ)]
        (root : UVChainVertex ℓ) {s : Finset (UVChainInsertion ℓ)}
        {p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)}, p ∈ diagramWickMatchingLists s →
        (∀ k, UVReach (diagramWickProjectedEdges Sigma.fst p) (uvChainSlot ℓ root) k) →
        ∀ x : PAMTorus L,
          uvFullDiagramMass volume (P : ℝ) root (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p)
            (uvChainEdgeKind ℓ) (physicalUVDiagramKernel4 L u m δ φ) x ≤
            ((C ^ (Fintype.card (UVChainInsertion ℓ) + Fintype.card K + p.length) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨C, hbound⟩ := physicalUVDiagramKernel4_bounds P hκ hφ hc
  refine ⟨C, ?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ K hK hKe ℓ hOrd root s p hp hConn x
  obtain ⟨hMass, hSup⟩ := hbound hL₁ hu hku hm hδ hδ₁
  letI : (volume : Measure (PAMTorus L)).IsNegInvariant := by
    constructor
    rw [volume_pi]
    exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
      (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
      (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq
  exact uvConnectedChainWickDiagram_mass_le ℓ (volume : Measure (PAMTorus L)) (Nat.cast_nonneg P) _
    (physicalUVDiagramKernel4_neg hL₁ u m δ hφ hc)
    (physicalUVDiagramKernel4_measurable hL₁ hu (hκ.trans_le hku) m δ hφ hc) C
    (fun x y => by simp only [dist_eq_norm, sub_zero]) hMass hSup root hp hConn x

end PAM4D
