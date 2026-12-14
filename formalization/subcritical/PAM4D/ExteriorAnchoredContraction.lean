import PAM4D.ConnectorSourceNorm
import PAM4D.MixedDiagonalWeight
import PAM4D.PhysicalDiagram

/-!
# Anchored contraction with arbitrary exterior endpoint families
-/

open Function MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {ι κ : Type*} [Finite ι] [Finite κ]

/-- Anchored diameter weight of the complete relative exterior family. -/
def relativeEndpointWeight (r : ℝ) (P : ℕ) {I : Type*} (z : I → PAMTorus L) : ℝ≥0∞ :=
  spatialWeight P r (Metric.diam (insert 0 (Set.range z)))

omit [Fact (0 < L)] in
private theorem anchorDiameter_eq_iSup {I : Type*} [Finite I] (z : I → PAMTorus L) :
    Metric.diam (insert 0 (Set.range z)) =
      ⨆ p : Option I × Option I, dist (p.1.elim 0 z) (p.2.elim 0 z) := by
  have hRange : Set.range (fun p : Option I ↦ p.elim 0 z) = insert 0 (Set.range z) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      cases p <;> simp
    · rintro (rfl | ⟨p, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some p, rfl⟩
  rw [← hRange]
  set v : Option I → PAMTorus L := fun i ↦ i.elim 0 z
  letI : Fintype I := Fintype.ofFinite I
  have hFin := (Set.finite_range (fun p : Option I × Option I ↦ dist (v p.1) (v p.2))).bddAbove
  refine le_antisymm ?_ (ciSup_le fun p ↦ ?_)
  · refine Metric.diam_le_of_forall_dist_le ((dist_nonneg : 0 ≤ dist (v none) (v none)).trans
      (le_ciSup hFin (none, none))) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact le_ciSup hFin (i, j)
  · exact Metric.dist_le_diam_of_mem (Set.finite_range v).isBounded (mem_range_self _) (mem_range_self _)

theorem relativeEndpointWeight_measurable (r : ℝ) (P : ℕ) {I : Type*} [Finite I] :
    Measurable (relativeEndpointWeight (L := L) r P (I := I)) := by
  have hcoord (i : Option I) : Measurable (fun z : I → PAMTorus L ↦ i.elim 0 z) := by
    cases i with
    | none => exact measurable_const
    | some i => exact measurable_pi_apply i
  have hD : Measurable (fun z : I → PAMTorus L ↦ Metric.diam (insert 0 (Set.range z))) := by
    simp_rw [anchorDiameter_eq_iSup]
    exact Measurable.iSup fun p ↦ (hcoord p.1).dist (hcoord p.2)
  change Measurable (fun z : I → PAMTorus L ↦
    ENNReal.ofReal ((1 + Metric.diam (insert 0 (Set.range z)) / r) ^ (P : ℝ)))
  simp only [Real.rpow_natCast]
  exact ((measurable_const.add (hD.div_const r)).pow_const _).ennreal_ofReal

/-- The left and right external endpoints are retained exactly, with a
single chosen exterior anchor and the connector displacement between the
two daughter origins. -/
def relativeExteriorGlue (a : ι ⊕ κ) (u : ι → PAMTorus L) (v : κ → PAMTorus L)
    (d : PAMTorus L) (i : ι ⊕ κ) : PAMTorus L :=
  let z := Sum.elim u (fun j ↦ d + v j)
  z i - z a

omit [Fact (0 < L)] in
/-- The ordinary anchored diameter on the complete exterior family
splits over the two daughter diameters and the connector displacement. -/
theorem relativeExteriorGlue_weight_le {r : ℝ} (hr : 0 < r) (P : ℕ)
    (a : ι ⊕ κ) (u : ι → PAMTorus L) (v : κ → PAMTorus L) (d : PAMTorus L) :
    relativeEndpointWeight r P (relativeExteriorGlue a u v d) ≤
      relativeEndpointWeight r P u * spatialWeight P r (dist (0 : PAMTorus L) d) *
        relativeEndpointWeight r P v := by
  let z := Sum.elim u (fun j ↦ d + v j)
  let V₂ := Set.range (fun j : κ ↦ d + v j)
  have hz : Set.range z = Set.range u ∪ V₂ := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl (mem_range_self i)
      | inr i => exact Or.inr (mem_range_self i)
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  have hOrigin : (0 : PAMTorus L) ∈ Set.range (relativeExteriorGlue a u v d) := ⟨a, sub_self _⟩
  have hShift : Isometry (fun x : PAMTorus L ↦ x - z a) := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  have hD :
      Metric.diam (insert 0 (Set.range (relativeExteriorGlue a u v d))) = Metric.diam (Set.range z) := by
    rw [Set.insert_eq_of_mem hOrigin]
    change Metric.diam (Set.range ((fun x ↦ x - z a) ∘ z)) = _
    rw [Set.range_comp, hShift.diam_image]
  have hShift₂ : Isometry (fun x : PAMTorus L ↦ d + x) := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  have hRange₂ : insert d V₂ = (fun x : PAMTorus L ↦ d + x) '' insert 0 (Set.range v) := by
    change insert d (Set.range ((fun x ↦ d + x) ∘ v)) = _
    rw [Set.image_insert_eq, Set.range_comp, add_zero]
  have hD₂ : Metric.diam (insert d V₂) = Metric.diam (insert 0 (Set.range v)) := by
    rw [hRange₂, hShift₂.diam_image]
  unfold relativeEndpointWeight
  rw [hD, hz, ← hD₂]
  exact spatialWeight_binary_bound (P := (P : ℝ)) (Nat.cast_nonneg P) hr (Set.range u) V₂ 0 d
    (Set.finite_range u).isBounded (Set.finite_range _).isBounded

/-- The deconvolved Haar row weight dominates the displacement factor
of the physical metric at the actual smoothing radius. -/
theorem compactTorusHeatWeight_dominates_metric_radius {r : ℝ} (hr : 0 < r) (P : ℕ)
    (x : PAMTorus L) :
    spatialWeight P r (dist x 0) ≤ compactTorusHeatWeight L r P x := by
  unfold compactTorusHeatWeight periodHeatWeight spatialWeight
  apply le_iInf
  intro k
  have h := torusProjection4_dist_le_lift L (torusRepresentative4 L x + gridPoint L k)
  rw [torusProjection4_add_grid, torusProjection4_representative] at h
  apply ENNReal.ofReal_le_ofReal
  unfold heatWeight
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_left (div_le_div_of_nonneg_right h hr.le) _) _

/-- Generic anchored tested contraction over both complete exterior
families. The estimate retains arbitrary reference measures on the
daughters and loses no volume factor. -/
theorem relativeExteriorGlue_tested_bound {r : ℝ} (hr : 0 < r) (P : ℕ) (a : ι ⊕ κ)
    (μ : Measure (ι → PAMTorus L)) (ν : Measure (κ → PAMTorus L)) [SFinite μ] [SFinite ν]
    (F : (ι → PAMTorus L) → ℂ) (G : (κ → PAMTorus L) → ℂ) (H : PAMTorus L → ℂ)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (ψ : (ι ⊕ κ → PAMTorus L) → ℂ)
    (hψ : ∀ z, ‖ψ z‖ₑ ≤ relativeEndpointWeight r P z) :
    ‖∫ z : ((ι → PAMTorus L) × PAMTorus L) × (κ → PAMTorus L),
      F z.1.1 * H (-z.1.2) * G z.2 * ψ (relativeExteriorGlue a z.1.1 z.2 z.1.2)
      ∂((μ.prod volume).prod ν)‖ₑ ≤
    (∫⁻ d : PAMTorus L, compactTorusHeatWeight L r P (-d) * ‖H (-d)‖ₑ) *
      (∫⁻ u, relativeEndpointWeight r P u * ‖F u‖ₑ ∂μ) *
      (∫⁻ v, relativeEndpointWeight r P v * ‖G v‖ₑ ∂ν) := by
  let f (u : ι → PAMTorus L) := relativeEndpointWeight r P u * ‖F u‖ₑ
  let g (v : κ → PAMTorus L) := relativeEndpointWeight r P v * ‖G v‖ₑ
  let h (d : PAMTorus L) := compactTorusHeatWeight L r P (-d) * ‖H (-d)‖ₑ
  let Ψ (z : ((ι → PAMTorus L) × PAMTorus L) × (κ → PAMTorus L)) :=
    F z.1.1 * H (-z.1.2) * G z.2 * ψ (relativeExteriorGlue a z.1.1 z.2 z.1.2)
  have hf : Measurable f := (relativeEndpointWeight_measurable r P).mul hF.enorm
  have hg : Measurable g := (relativeEndpointWeight_measurable r P).mul hG.enorm
  have hh : Measurable h :=
    ((compactTorusHeatWeight_measurable L r P).comp measurable_neg).mul (hH.comp measurable_neg).enorm
  have hDom (z : ((ι → PAMTorus L) × PAMTorus L) × (κ → PAMTorus L)) :
      ‖Ψ z‖ₑ ≤ f z.1.1 * h z.1.2 * g z.2 := by
    have hDist : dist (0 : PAMTorus L) z.1.2 = dist (-z.1.2) 0 := by
      rw [dist_eq_norm, dist_eq_norm, zero_sub, sub_zero]
    have hWeight := (relativeExteriorGlue_weight_le hr P a z.1.1 z.2 z.1.2).trans
      (mul_le_mul_right' (mul_le_mul_left' (hDist ▸ compactTorusHeatWeight_dominates_metric_radius hr P (-z.1.2)) _) _)
    simp only [Ψ, enorm_mul]
    exact (mul_le_mul_left' ((hψ _).trans hWeight) _).trans_eq (by simp only [f, g, h]; ac_rfl)
  refine (enorm_integral_le_lintegral_enorm Ψ).trans ((lintegral_mono hDom).trans_eq ?_)
  have hProd : Measurable
      (fun z : ((ι → PAMTorus L) × PAMTorus L) × (κ → PAMTorus L) ↦ f z.1.1 * h z.1.2 * g z.2) :=
    ((hf.comp (measurable_fst.comp measurable_fst)).mul (hh.comp (measurable_snd.comp measurable_fst))).mul
      (hg.comp measurable_snd)
  rw [lintegral_prod _ hProd.aemeasurable]
  simp_rw [lintegral_const_mul _ hg]
  have hLeft : Measurable (fun z : (ι → PAMTorus L) × PAMTorus L ↦ f z.1 * h z.2) :=
    (hf.comp measurable_fst).mul (hh.comp measurable_snd)
  rw [lintegral_mul_const _ hLeft, lintegral_prod _ hLeft.aemeasurable]
  simp_rw [lintegral_const_mul _ hh]
  rw [lintegral_mul_const _ hf]
  simp only [h, f, g, mul_comm (compactTorusHeatWeight L r P _),
    mul_comm (relativeEndpointWeight r P _)]
  ac_rfl

omit [Fact (0 < L)] in
/-- Deletion or reordering of the exterior coordinates cannot increase
the anchored weight. -/
theorem relativeEndpointWeight_restrict {r : ℝ} (hr : 0 < r) (P : ℕ)
    {I J : Type*} [Finite I] (e : J → I) (z : I → PAMTorus L) :
    relativeEndpointWeight r P (z ∘ e) ≤ relativeEndpointWeight r P z := by
  have hSubset : insert 0 (Set.range (z ∘ e)) ⊆ insert 0 (Set.range z) :=
    Set.insert_subset_insert (fun _ ⟨j, hj⟩ ↦ ⟨e j, hj⟩)
  have hBound := ((Set.finite_range z).isBounded).insert (0 : PAMTorus L)
  have hDiam := Metric.diam_mono hSubset hBound
  unfold relativeEndpointWeight spatialWeight
  simp only [Real.rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (div_le_div_of_nonneg_right hDiam hr.le) _) _)

/-- In the upward source the two connector coordinates belong to the
same daughter family, and the other coordinates survive as a projection. -/
theorem relativeEndpointUpward_tested_normalized {r : ℝ} (hr : 0 < r) (P k : ℕ)
    {I J : Type*} [Finite I] (i j : I) (e : J → I) (μ : Measure (I → PAMTorus L))
    (F : (I → PAMTorus L) → ℂ) (H : PAMTorus L → ℂ) (ψ : (J → PAMTorus L) → ℂ)
    (hF : Measurable F)
    (hψ : ∀ z, ‖ψ z‖ₑ ≤ relativeEndpointWeight r P z) (K C : ℝ≥0∞)
    (hH : ∀ d, ‖H d‖ₑ ≤ K) (hK : ENNReal.ofReal (r ^ 2) * K ≤ C) :
    aritySpatialScale r k * ‖∫ z, F z * H (z i - z j) * ψ (z ∘ e) ∂μ‖ₑ ≤
      C * (aritySpatialScale r (k + 1) * (∫⁻ z, relativeEndpointWeight r P z * ‖F z‖ₑ ∂μ)) := by
  apply upward_weighted_arity_normalization hr k _ hK
  rw [← lintegral_const_mul _ ((relativeEndpointWeight_measurable r P).mul hF.enorm)]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z ↦ ?_)
  simp only [enorm_mul]
  exact (mul_le_mul' (mul_le_mul_left' (hH _) _) ((hψ _).trans
    (relativeEndpointWeight_restrict hr P e z))).trans_eq (by ac_rfl)

/-- The two-block source has the right normalized arity cost on its
actual exterior family and permits the anchor in either daughter. -/
theorem relativeExteriorGlue_tested_normalized {r : ℝ} (hr : 0 < r) (P : ℕ) {k a b : ℕ}
    (hab : a + b = k + 1) (anchor : ι ⊕ κ)
    (μ : Measure (ι → PAMTorus L)) (ν : Measure (κ → PAMTorus L)) [SFinite μ] [SFinite ν]
    (F : (ι → PAMTorus L) → ℂ) (G : (κ → PAMTorus L) → ℂ) (H : PAMTorus L → ℂ)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (ψ : (ι ⊕ κ → PAMTorus L) → ℂ) (hψ : ∀ z, ‖ψ z‖ₑ ≤ relativeEndpointWeight r P z)
    (C : ℝ≥0∞) (hK : ENNReal.ofReal (r⁻¹ ^ 2) *
      (∫⁻ d : PAMTorus L, compactTorusHeatWeight L r P (-d) * ‖H (-d)‖ₑ) ≤ C) :
    aritySpatialScale r k * ‖∫ z : ((ι → PAMTorus L) × PAMTorus L) × (κ → PAMTorus L),
      F z.1.1 * H (-z.1.2) * G z.2 * ψ (relativeExteriorGlue anchor z.1.1 z.2 z.1.2)
      ∂((μ.prod volume).prod ν)‖ₑ ≤
      C * (aritySpatialScale r a * (∫⁻ u, relativeEndpointWeight r P u * ‖F u‖ₑ ∂μ)) *
        (aritySpatialScale r b * (∫⁻ v, relativeEndpointWeight r P v * ‖G v‖ₑ ∂ν)) :=
  binary_weighted_arity_normalization hr hab
    (relativeExteriorGlue_tested_bound hr P anchor μ ν F G H hF hG hH ψ hψ) hK

end PAM4D
