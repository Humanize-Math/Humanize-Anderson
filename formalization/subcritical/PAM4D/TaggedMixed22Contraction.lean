import PAM4D.TaggedAnchoredAttachments
import PAM4D.Contraction

/-!
# Anchored norm of the mixed two-covariance contraction
-/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

private theorem uvVertexDiameter_eq_diam_range {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (z : Fin (n + 1) → X) : uvVertexDiameter z = Metric.diam (Set.range z) := by
  apply le_antisymm
  · unfold uvVertexDiameter
    refine Finset.sup'_le _ _ fun p _ => ?_
    exact Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded (mem_range_self _) (mem_range_self _)
  · refine Metric.diam_le_of_forall_dist_le (uvVertexDiameter_nonneg _) ?_
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact Finset.le_sup' (fun p : Fin (n + 1) × Fin (n + 1) => dist (z p.1) (z p.2)) (Finset.mem_univ (i,j))

omit [Fact (0 < L)] in
private theorem uvVertexDiameter_sub_const {n : ℕ} (u : Fin (n + 1) → PAMTorus L) (x : PAMTorus L) :
    uvVertexDiameter (fun j => u j - x) = uvVertexDiameter u := by
  simp only [uvVertexDiameter_eq_diam_range]
  change Metric.diam (Set.range ((fun d : PAMTorus L => d - x) ∘ u)) = _
  rw [Set.range_comp]
  have hIso : Isometry (fun d : PAMTorus L => d - x) := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  exact hIso.diam_image _

omit [Fact (0 < L)] in
private theorem taggedSplitSlots4_complete (q : Fin 3) (flip : Bool)
    (p : (Fin 4 → PAMTorus L) × (Fin 4 → PAMTorus L)) (j : Fin 3) :
    (taggedSplitSlots4 q flip p j).1 ∈ Set.range p.1 ∪ Set.range p.2 ∧
      (taggedSplitSlots4 q flip p j).2 ∈ Set.range p.1 ∪ Set.range p.2 := by
  have hC : p.1 0 ∈ Set.range p.1 ∪ Set.range p.2 ∧ p.2 1 ∈ Set.range p.1 ∪ Set.range p.2 :=
    ⟨Or.inl (mem_range_self _), Or.inr (mem_range_self _)⟩
  have hL : p.1 2 ∈ Set.range p.1 ∪ Set.range p.2 ∧ p.1 3 ∈ Set.range p.1 ∪ Set.range p.2 :=
    ⟨Or.inl (mem_range_self _), Or.inl (mem_range_self _)⟩
  have hR : p.2 2 ∈ Set.range p.1 ∪ Set.range p.2 ∧ p.2 3 ∈ Set.range p.1 ∪ Set.range p.2 :=
    ⟨Or.inr (mem_range_self _), Or.inr (mem_range_self _)⟩
  fin_cases q <;> cases flip <;> fin_cases j <;> first | exact hC | exact hL | exact hR

omit [Fact (0 < L)] in
private theorem taggedSplitEndpoints4_complete (q : Fin 3) (flip : Bool)
    (p : (Fin 4 → PAMTorus L) × (Fin 4 → PAMTorus L)) :
    Set.range (taggedSplitEndpoints4 q flip p) ⊆ Set.range p.1 ∪ Set.range p.2 := by
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact (taggedSplitSlots4_complete q flip p 0).1
  · exact (taggedSplitSlots4_complete q flip p 0).2
  · exact (taggedSplitSlots4_complete q flip p 1).1
  · exact (taggedSplitSlots4_complete q flip p 1).2
  · exact (taggedSplitSlots4_complete q flip p 2).1
  · exact (taggedSplitSlots4_complete q flip p 2).2

/-- Put the left anchor at zero and the right anchor at displacement `d`
from the first block's internal endpoint. The original slot ordering is
then recovered by anchoring the exterior of the glued pair. -/
def taggedMixed22Placement4 (q : Fin 3) (flip : Bool)
    (u v : Fin 3 → PAMTorus L) (d : PAMTorus L) : Fin 5 → PAMTorus L :=
  taggedDiagonalSplitRelative4 q flip (Fin.cons 0 u,
    fun j => (u 0 + d) + Fin.cons (α := fun _ => PAMTorus L) 0 v j)

/-- Anchor any surviving selection of endpoints of two joined blocks.
Only membership in the two input blocks enters the diameter estimate. -/
theorem taggedJoinedExterior4_weight {a b k : ℕ} {r : ℝ} (hr : 0 < r) (P : ℕ)
    (u : Fin a → PAMTorus L) (v : Fin b → PAMTorus L) (i : Fin (a + 1)) (d : PAMTorus L)
    (z : Fin (k + 1) → PAMTorus L)
    (hSub : Set.range z ⊆ Set.range (Fin.cons (α := fun _ => PAMTorus L) 0 u) ∪
      Set.range (fun j => (Fin.cons (α := fun _ => PAMTorus L) 0 u i + d) +
        Fin.cons (α := fun _ => PAMTorus L) 0 v j)) :
    ENNReal.ofReal (uvScaledExteriorWeight r P (fun j : Fin k => z j.succ - z 0)) ≤
      ENNReal.ofReal (uvScaledExteriorWeight r P u) *
        ENNReal.ofReal (uvScaledRelativeWeight r P d) * ENNReal.ofReal (uvScaledExteriorWeight r P v) := by
  let l := Fin.cons (α := fun _ => PAMTorus L) 0 u
  let r' (j : Fin (b + 1)) := (l i + d) + Fin.cons (α := fun _ => PAMTorus L) 0 v j
  have hCons : Fin.cons (α := fun _ => PAMTorus L) 0 (fun j : Fin k => z j.succ - z 0) =
      fun j => z j - z 0 := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp only [Fin.cons_zero, sub_self]
    · rfl
  have hA := (Set.finite_range l).isBounded
  have hB := (Set.finite_range r').isBounded
  have hDiam := diameter_binary_bound (Set.range l) (Set.range r') (l i) (r' 0) hA hB
  rw [Set.insert_eq_of_mem (mem_range_self i), Set.insert_eq_of_mem (mem_range_self 0)] at hDiam
  have hRight : Metric.diam (Set.range r') = uvVertexDiameter (Fin.cons (α := fun _ => PAMTorus L) 0 v) := by
    change Metric.diam (Set.range ((fun d' : PAMTorus L => (l i + d) + d') ∘
      Fin.cons (α := fun _ => PAMTorus L) 0 v)) = _
    rw [Set.range_comp, uvVertexDiameter_eq_diam_range]
    have hIso : Isometry (fun d' : PAMTorus L => (l i + d) + d') := Isometry.of_dist_eq fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    exact hIso.diam_image _
  have hDist : dist (l i) (r' 0) = dist d 0 := by
    change dist (l i) ((l i + d) + 0) = dist d 0
    rw [add_zero, dist_eq_norm, dist_eq_norm, sub_zero, show l i - (l i + d) = -d by abel, norm_neg]
  have hz : uvVertexDiameter (Fin.cons (α := fun _ => PAMTorus L) 0 (fun j : Fin k => z j.succ - z 0)) ≤
      uvVertexDiameter l + dist d 0 + uvVertexDiameter (Fin.cons (α := fun _ => PAMTorus L) 0 v) := by
    rw [hCons, uvVertexDiameter_sub_const, uvVertexDiameter_eq_diam_range z]
    have h := Metric.diam_mono hSub (hA.union hB)
    rw [hDist, hRight, ← uvVertexDiameter_eq_diam_range] at hDiam
    exact h.trans hDiam
  have hw := spatialWeight_le_mul (P := (P : ℝ)) (by positivity) hr
    (uvVertexDiameter_nonneg _) (uvVertexDiameter_nonneg l) dist_nonneg (uvVertexDiameter_nonneg _) hz
  simpa only [spatialWeight, Real.rpow_natCast, uvScaledExteriorWeight, uvScaledRelativeWeight] using hw

theorem taggedMixed22Placement4_weight {r : ℝ} (hr : 0 < r) (P : ℕ) (q : Fin 3) (flip : Bool)
    (u v : Fin 3 → PAMTorus L) (d : PAMTorus L) :
    ENNReal.ofReal (uvScaledExteriorWeight r P (taggedMixed22Placement4 q flip u v d)) ≤
      ENNReal.ofReal (uvScaledExteriorWeight r P u) *
        ENNReal.ofReal (uvScaledRelativeWeight r P d) * ENNReal.ofReal (uvScaledExteriorWeight r P v) :=
  taggedJoinedExterior4_weight hr P u v 1 d _ (taggedSplitEndpoints4_complete q flip _)

/-- Weighted total variation of a daughter density in anchored coordinates. -/
def taggedCovarianceWeightedMass4 (r : ℝ) (P : ℕ) (μ : Measure (Fin 3 → PAMTorus L))
    (F : (Fin 3 → PAMTorus L) → ℂ) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (uvScaledExteriorWeight r P u) * ‖F u‖ₑ ∂μ

/-- Weighted norm of the connector as a function of its displacement. -/
def taggedConnectorWeightedMass4 (r : ℝ) (P : ℕ) (H : PAMTorus L → ℂ) : ℝ≥0∞ :=
  ∫⁻ d, ENNReal.ofReal (uvScaledRelativeWeight r P d) * ‖H d‖ₑ

/-- Actual tested anchored contraction of the two covariance daughters
through an even connector, in coordinates centered at the internal port.
The reference measures retain any singular diagonal parts of the inputs. -/
def taggedMixed22Tested4 (μ ν : Measure (Fin 3 → PAMTorus L))
    (F : (Fin 3 → PAMTorus L) → ℂ) (H : PAMTorus L → ℂ) (G : (Fin 3 → PAMTorus L) → ℂ)
    (q : Fin 3) (flip : Bool) (ψ : (Fin 5 → PAMTorus L) → ℂ) : ℂ :=
  ∫ u, ∫ d, ∫ v, F u * H d * G v * ψ (taggedMixed22Placement4 q flip u v d) ∂ν ∂volume ∂μ

/-- The tested contraction equals integration in the original absolute
right attachment coordinate, with the physical Haar connector. -/
theorem taggedMixed22Tested4_absolute (μ ν : Measure (Fin 3 → PAMTorus L))
    (F : (Fin 3 → PAMTorus L) → ℂ) (H : PAMTorus L → ℂ) (G : (Fin 3 → PAMTorus L) → ℂ)
    (hEven : ∀ d, H (-d) = H d) (q : Fin 3) (flip : Bool) (ψ : (Fin 5 → PAMTorus L) → ℂ) :
    taggedMixed22Tested4 μ ν F H G q flip ψ =
      ∫ u, ∫ ζ, ∫ v, F u * H (u 0 - ζ) * G v *
        ψ (taggedDiagonalSplitRelative4 q flip (Fin.cons 0 u,
          fun j => ζ + Fin.cons (α := fun _ => PAMTorus L) 0 v j)) ∂ν ∂volume ∂μ := by
  unfold taggedMixed22Tested4
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  let f (ζ : PAMTorus L) := ∫ v, F u * H (u 0 - ζ) * G v *
    ψ (taggedDiagonalSplitRelative4 q flip (Fin.cons 0 u,
      fun j => ζ + Fin.cons (α := fun _ => PAMTorus L) 0 v j)) ∂ν
  have hmp : MeasurePreserving (MeasurableEquiv.addLeft (u 0)) volume volume :=
    volume_preserving_pi fun j => measurePreserving_add_left volume (u 0 j)
  have h := hmp.integral_comp' f
  change (∫ d, f (u 0 + d)) = ∫ ζ, f ζ at h
  change _ = ∫ ζ, f ζ
  rw [← h]
  apply integral_congr_ae
  refine .of_forall fun d => ?_
  unfold f
  dsimp only
  rw [show u 0 - (u 0 + d) = -d by abel, hEven]
  rfl

/-- A tested product with factored endpoint weights integrates each
anchor block and the connector displacement exactly once. -/
theorem taggedTestedProduct4_weighted {U V Z : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) (F : U → ℂ) (H : PAMTorus L → ℂ) (G : V → ℂ)
    (wU : U → ℝ≥0∞) (wD : PAMTorus L → ℝ≥0∞) (wV : V → ℝ≥0∞)
    (hF : Measurable F) (hH : Measurable H) (hG : Measurable G)
    (hU : Measurable wU) (hD : Measurable wD) (hV : Measurable wV)
    (place : U → V → PAMTorus L → Z) (ψ : Z → ℂ)
    (hψ : ∀ u v d, ‖ψ (place u v d)‖ₑ ≤ wU u * wD d * wV v) :
    ‖∫ u, ∫ d, ∫ v, F u * H d * G v * ψ (place u v d) ∂ν ∂volume ∂μ‖ₑ ≤
      (∫⁻ u, wU u * ‖F u‖ₑ ∂μ) * (∫⁻ d, wD d * ‖H d‖ₑ) * (∫⁻ v, wV v * ‖G v‖ₑ ∂ν) := by
  let a (u : U) := wU u * ‖F u‖ₑ
  let b (v : V) := wV v * ‖G v‖ₑ
  let c (d : PAMTorus L) := wD d * ‖H d‖ₑ
  have ha : Measurable a := hU.mul hF.enorm
  have hb : Measurable b := hV.mul hG.enorm
  have hc : Measurable c := hD.mul hH.enorm
  let f (u : U) (d : PAMTorus L) (v : V) := F u * H d * G v * ψ (place u v d)
  change ‖∫ u, ∫ d, ∫ v, f u d v ∂ν ∂volume ∂μ‖ₑ ≤ _
  calc
    _ ≤ ∫⁻ u, ∫⁻ d, ∫⁻ v, ‖f u d v‖ₑ ∂ν ∂volume ∂μ :=
      (enorm_integral_le_lintegral_enorm _).trans <| lintegral_mono fun u =>
        (enorm_integral_le_lintegral_enorm _).trans <| lintegral_mono fun d => enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ u, ∫⁻ d, ∫⁻ v, (a u * c d) * b v ∂ν ∂volume ∂μ := by
      refine lintegral_mono fun u => lintegral_mono fun d => lintegral_mono fun v => ?_
      simp only [f, a, b, c, enorm_mul]
      exact (mul_le_mul_left' (hψ u v d) _).trans_eq (by ac_rfl)
    _ = _ := by
      change (∫⁻ u, ∫⁻ d, ∫⁻ v, (a u * c d) * b v ∂ν ∂volume ∂μ) =
        (∫⁻ u, a u ∂μ) * (∫⁻ d, c d) * (∫⁻ v, b v ∂ν)
      simp_rw [lintegral_const_mul _ hb, mul_assoc, lintegral_const_mul _ (hc.mul_const _)]
      rw [lintegral_mul_const _ hc, lintegral_mul_const _ ha]

/-- The daughter and connector weights multiply with no additional torus
volume factor. This is the weighted bound on all tests of the exact
anchored placement, for any of the six physical slot assignments. -/
theorem taggedMixed22Tested4_weighted {r : ℝ} (hr : 0 < r) (P : ℕ)
    (μ ν : Measure (Fin 3 → PAMTorus L)) (F : (Fin 3 → PAMTorus L) → ℂ)
    (H : PAMTorus L → ℂ) (G : (Fin 3 → PAMTorus L) → ℂ)
    (hF : Measurable F) (hH : Measurable H) (hG : Measurable G) (q : Fin 3) (flip : Bool)
    (ψ : (Fin 5 → PAMTorus L) → ℂ) (hψ : ∀ z, ‖ψ z‖ₑ ≤ ENNReal.ofReal (uvScaledExteriorWeight r P z)) :
    ‖taggedMixed22Tested4 μ ν F H G q flip ψ‖ₑ ≤
      taggedCovarianceWeightedMass4 r P μ F * taggedConnectorWeightedMass4 r P H *
        taggedCovarianceWeightedMass4 r P ν G :=
  taggedTestedProduct4_weighted μ ν F H G _ _ _ hF hH hG
    (uvScaledExteriorWeight_continuous r P L).measurable.ennreal_ofReal
    (uvScaledRelativeWeight_continuous r P L).measurable.ennreal_ofReal
    (uvScaledExteriorWeight_continuous r P L).measurable.ennreal_ofReal
    (taggedMixed22Placement4 q flip) ψ
    (fun u v d => (hψ _).trans (taggedMixed22Placement4_weight hr P q flip u v d))

/-- Physical short-clock connector after moving an endpoint heat of
width `δr²` from each daughter into the contraction. -/
def taggedMixed22Head4 (δ r : ℝ) (m : ℂ) (d : PAMTorus L) : ℂ :=
  (2 * r ^ 2 : ℝ) * Complex.exp (-m * (r ^ 2 : ℝ)) *
    (compactTorusHeat4 L ((1 - 2 * δ) * r ^ 2) d : ℂ)

theorem taggedMixed22Head4_measurable (δ r : ℝ) (m : ℂ) :
    Measurable (taggedMixed22Head4 (L := L) δ r m) :=
  measurable_const.mul (Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L _))

/-- The true deconvolved real-time connector contributes `O(r²)` in the
mixed contraction, uniformly over both complex mass labels. -/
theorem taggedMixed22Head4_weighted (P : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℝ} [Fact (0 < L)], 0 < r → ∀ {m : ℂ}, 0 ≤ m.re →
      taggedConnectorWeightedMass4 r P (taggedMixed22Head4 (L := L) δ r m) ≤ ENNReal.ofReal (C * r ^ 2) := by
  obtain ⟨K,hK,hHeat⟩ := compactTorusHeat4_scaled_weighted P
  refine ⟨2 * K * (2 : ℝ) ^ P, by positivity, ?_⟩
  intro L r hL hr m hm
  let t := (1 - 2 * δ) * r ^ 2
  let c : ℂ := (2 * r ^ 2 : ℝ) * Complex.exp (-m * (r ^ 2 : ℝ))
  let w (d : PAMTorus L) := uvScaledRelativeWeight r P d
  let p (d : PAMTorus L) := compactTorusHeat4 L t d
  have ht : 0 < t := mul_pos (by linarith) (sq_pos_of_pos hr)
  have hW := uvScaledRelativeWeight_continuous r P L
  have hw (d : PAMTorus L) : 0 ≤ w d := zero_le_one.trans (uvScaledRelativeWeight_one_le hr P d)
  have hp (d : PAMTorus L) : 0 ≤ p d := periodHeat4Real_nonneg _ _ _
  have hpM : Measurable p := compactTorusHeat4_measurable L t
  obtain ⟨U, hU⟩ := (isCompact_range hW).bddAbove
  obtain ⟨D,hD,hSup⟩ := periodHeat4Real_uniform
  have hU₀ := (hw 0).trans (hU (mem_range_self 0))
  have hI : Integrable (fun d => w d * p d) := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound (hW.measurable.mul hpM).aestronglyMeasurable
      (U * (D * (t⁻¹ ^ 2 + L⁻¹ ^ 4))) (.of_forall fun d => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (hw d) (hp d))]
    exact mul_le_mul (hU (mem_range_self d)) (hSup Fact.out ht _) (hp d) hU₀
  have hroot : Real.sqrt t / r ≤ 1 := by
    apply (div_le_iff₀ hr).mpr
    rw [one_mul, ← Real.sqrt_sq hr.le]
    apply Real.sqrt_le_sqrt
    exact (mul_le_mul_of_nonneg_right (by linarith : 1 - 2 * δ ≤ 1) (sq_nonneg r)).trans_eq (one_mul _)
  have hbase : 1 + Real.sqrt t / r ≤ 2 := by linarith
  have hMoment : (∫ d, w d * p d) ≤ K * 2 ^ P :=
    (hHeat hr ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      hbase P) hK)
  have hc : ‖c‖ ≤ 2 * r ^ 2 := by
    have he : ‖Complex.exp (-m * (r ^ 2 : ℝ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hm (sq_nonneg r))
    change ‖((2 * r ^ 2 : ℝ) : ℂ) * Complex.exp (-m * (r ^ 2 : ℝ))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) he
  unfold taggedConnectorWeightedMass4
  calc
    (∫⁻ d, ENNReal.ofReal (w d) * ‖taggedMixed22Head4 (L := L) δ r m d‖ₑ) =
        ENNReal.ofReal ‖c‖ * ∫⁻ d, ENNReal.ofReal (w d * p d) := by
      rw [← lintegral_const_mul _ (hW.measurable.mul hpM).ennreal_ofReal]
      apply lintegral_congr
      intro d
      change ENNReal.ofReal (w d) * ‖c * (p d : ℂ)‖ₑ = _
      rw [← ofReal_norm_eq_enorm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp d),
        ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (hw d)]
      ac_rfl
    _ = ENNReal.ofReal (‖c‖ * ∫ d, w d * p d) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun d => mul_nonneg (hw d) (hp d)),
        ENNReal.ofReal_mul (norm_nonneg _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      refine (mul_le_mul hc hMoment (integral_nonneg fun d => mul_nonneg (hw d) (hp d)) (by positivity)).trans_eq ?_
      ring)

/-- The three physical mixed terms that remain after removing the
diagonal–diagonal contraction at this slot placement. -/
def taggedMixed22Correction4 (μ ν : Measure (Fin 3 → PAMTorus L))
    (F R : (Fin 3 → PAMTorus L) → ℂ) (H : PAMTorus L → ℂ) (G S : (Fin 3 → PAMTorus L) → ℂ)
    (q : Fin 3) (flip : Bool) (ψ : (Fin 5 → PAMTorus L) → ℂ) : ℂ :=
  taggedMixed22Tested4 μ ν F H S q flip ψ + taggedMixed22Tested4 μ ν R H G q flip ψ +
    taggedMixed22Tested4 μ ν R H S q flip ψ

private theorem taggedMixed22Tested4_norm_bound {r : ℝ} (hr : 0 < r) (P : ℕ)
    (μ ν : Measure (Fin 3 → PAMTorus L)) {F G : (Fin 3 → PAMTorus L) → ℂ} {H : PAMTorus L → ℂ}
    (hF : Measurable F) (hH : Measurable H) (hG : Measurable G) (q : Fin 3) (flip : Bool)
    {ψ : (Fin 5 → PAMTorus L) → ℂ} (hψ : ∀ z, ‖ψ z‖ₑ ≤ ENNReal.ofReal (uvScaledExteriorWeight r P z))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hFbound : taggedCovarianceWeightedMass4 r P μ F ≤ ENNReal.ofReal a)
    (hHbound : taggedConnectorWeightedMass4 r P H ≤ ENNReal.ofReal c)
    (hGbound : taggedCovarianceWeightedMass4 r P ν G ≤ ENNReal.ofReal b) :
    ‖taggedMixed22Tested4 μ ν F H G q flip ψ‖ ≤ a * c * b := by
  have h := (taggedMixed22Tested4_weighted hr P μ ν F H G hF hH hG q flip ψ hψ).trans
    (mul_le_mul' (mul_le_mul' hFbound hHbound) hGbound)
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hc)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- On the physical short heat ray the mixed terms cost
`O(h²e⁻²ᵗ + h³)` in the arity-three scaling. Their input norms are the two
anchored smoothed daughter norms, and the bound tests every six-endpoint
placement. -/
theorem taggedMixed22Correction4_bound (P : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {L r h t A : ℝ} [Fact (0 < L)], 0 < r → 0 ≤ h → h ≤ 1 → 0 ≤ t → 0 ≤ A →
        ∀ {m : ℂ}, 0 ≤ m.re → ∀ (μ ν : Measure (Fin 3 → PAMTorus L))
          (F R G S : (Fin 3 → PAMTorus L) → ℂ), Measurable F → Measurable R → Measurable G → Measurable S →
          taggedCovarianceWeightedMass4 r P μ F ≤ ENNReal.ofReal (A * h) →
          taggedCovarianceWeightedMass4 r P ν G ≤ ENNReal.ofReal (A * h) →
          taggedCovarianceWeightedMass4 r P μ R ≤ ENNReal.ofReal (A * (h * Real.exp (-2 * t) + h ^ 2)) →
          taggedCovarianceWeightedMass4 r P ν S ≤ ENNReal.ofReal (A * (h * Real.exp (-2 * t) + h ^ 2)) →
          ∀ (q : Fin 3) (flip : Bool) (ψ : (Fin 5 → PAMTorus L) → ℂ),
            (∀ z, ‖ψ z‖ₑ ≤ ENNReal.ofReal (uvScaledExteriorWeight r P z)) →
            (r ^ 2)⁻¹ * ‖taggedMixed22Correction4 μ ν F R (taggedMixed22Head4 δ r m) G S q flip ψ‖ ≤
              C * A ^ 2 * (h ^ 2 * Real.exp (-2 * t) + h ^ 3) := by
  obtain ⟨C,hC,hConn⟩ := taggedMixed22Head4_weighted P hδ hδ'
  refine ⟨4 * C, by positivity, ?_⟩
  intro L r h t A hL hr hh hh1 ht hA m hm μ ν F R G S hF hR hG hS hFb hGb hRb hSb q flip ψ hψ
  let e := Real.exp (-2 * t)
  let z := h * e + h ^ 2
  have he : 0 ≤ e := Real.exp_nonneg _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz2 : z ≤ 2 * h := by
    dsimp [z]
    nlinarith only [mul_le_mul_of_nonneg_left he1 hh, mul_le_mul_of_nonneg_left hh1 hh]
  let H := taggedMixed22Head4 (L := L) δ r m
  have hH : Measurable H := taggedMixed22Head4_measurable δ r m
  have hHb : taggedConnectorWeightedMass4 r P H ≤ ENNReal.ofReal (C * r ^ 2) := hConn hr hm
  have hFn := taggedMixed22Tested4_norm_bound hr P μ ν hF hH hS q flip hψ
    (mul_nonneg hA hh) (mul_nonneg hA hz) (by positivity) hFb hHb hSb
  have hRn := taggedMixed22Tested4_norm_bound hr P μ ν hR hH hG q flip hψ
    (mul_nonneg hA hz) (mul_nonneg hA hh) (by positivity) hRb hHb hGb
  have hRSn := taggedMixed22Tested4_norm_bound hr P μ ν hR hH hS q flip hψ
    (mul_nonneg hA hz) (mul_nonneg hA hz) (by positivity) hRb hHb hSb
  have hAll : ‖taggedMixed22Correction4 μ ν F R H G S q flip ψ‖ ≤ C * r ^ 2 * A ^ 2 * (2 * h * z + z ^ 2) := by
    unfold taggedMixed22Correction4
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hFn hRn) hRSn).trans_eq ?_)
    ring
  calc
    _ ≤ C * A ^ 2 * (2 * h * z + z ^ 2) := by
      refine (mul_le_mul_of_nonneg_left hAll (by positivity)).trans_eq ?_
      field_simp [hr.ne']
      ring
    _ ≤ C * A ^ 2 * (4 * h * z) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right hz2 hz]
    _ = _ := by dsimp [z, e]; ring

/-- The actual smoothed four-endpoint diagonal covariance density, with
its original mixed tag coefficient. -/
def taggedCovarianceDiagonalDensity4 (δ r : ℝ) (a : ℂ) (z : Fin 3 → PAMTorus L) : ℂ :=
  a * (compactDiagonalProfile4 L (δ * r ^ 2) z : ℂ)

theorem taggedCovarianceDiagonalDensity4_measurable (δ r : ℝ) (a : ℂ) :
    Measurable (taggedCovarianceDiagonalDensity4 (L := L) δ r a) :=
  measurable_const.mul (Complex.continuous_ofReal.measurable.comp (compactDiagonalProfile4_measurable L _))

/-- The weight of the actual smoothed diagonal covariance is uniformly
bounded by the size of its coefficient in the arity-two norm. -/
theorem taggedCovarianceDiagonalDensity4_weighted (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L r : ℝ} [Fact (0 < L)], 0 < r → ∀ a : ℂ,
      taggedCovarianceWeightedMass4 r P volume (taggedCovarianceDiagonalDensity4 (L := L) δ r a) ≤
        ENNReal.ofReal (B * ‖a‖) := by
  obtain ⟨B,hB,hHeat⟩ := compactMixedDiagonalProfile4_weighted_at_scale P hδ.le
  refine ⟨B ^ 4, by positivity, ?_⟩
  intro L r hL hr a
  let t := δ * r ^ 2
  let w (z : Fin 3 → PAMTorus L) := uvScaledExteriorWeight r P z
  let f (z : Fin 3 → PAMTorus L) : ℂ := compactDiagonalProfile4 L t z
  have hw (z : Fin 3 → PAMTorus L) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z)
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨hI,hNorm⟩ := hHeat (n := 3) (L := L) hr ht ht le_rfl le_rfl
  simp only [compactMixedDiagonalProfile4_same] at hI hNorm
  have hNorm' : (∫ z, w z * ‖f z‖) ≤ B ^ 4 := hNorm
  unfold taggedCovarianceWeightedMass4
  calc
    (∫⁻ z, ENNReal.ofReal (w z) * ‖taggedCovarianceDiagonalDensity4 δ r a z‖ₑ) =
        ∫⁻ z, ENNReal.ofReal (‖a‖ * (w z * ‖f z‖)) := by
      apply lintegral_congr
      intro z
      change ENNReal.ofReal (w z) * ‖a * f z‖ₑ = _
      rw [← ofReal_norm_eq_enorm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_mul (norm_nonneg a), ENNReal.ofReal_mul (hw z)]
      exact mul_left_comm _ _ _
    _ = ENNReal.ofReal (‖a‖ * ∫ z, w z * ‖f z‖) := by
      have hI' : Integrable (fun z => w z * ‖f z‖) := hI
      rw [← ofReal_integral_eq_lintegral_ofReal (hI'.const_mul _)
        (.of_forall fun z => mul_nonneg (norm_nonneg _) (mul_nonneg (hw z) (norm_nonneg _))), integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hNorm' (norm_nonneg _)).trans_eq (mul_comm _ _))

end PAM4D
