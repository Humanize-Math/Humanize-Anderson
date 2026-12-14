import PAM4D.EndpointAnchoredNorm

/-!
# Complete stationary endpoint contraction
-/

open Function MeasureTheory Set
open scoped Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "haar" => (volume : Measure (PAMTorus L))
local notation "μ₂" => (Measure.prod (volume : Measure (PAMTorus L)) volume)

local instance endpointHaarNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

private def pairTranslate (a : T) : T × T ≃ᵐ T × T :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.addLeft a) (MeasurableEquiv.addLeft a)

private theorem pairTranslate_preserving (a : T) :
    MeasurePreserving (pairTranslate a) μ₂ μ₂ :=
  (measurePreserving_add_left haar a).prod (measurePreserving_add_left haar a)

private theorem haarTotal_ne_zero :
    haar (Set.univ : Set T) ≠ 0 := by
  rw [torusVolume4 L]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (Fact.out : 0 < L) 4))

private theorem haarTotal_ne_top :
    haar (Set.univ : Set T) ≠ ⊤ := by
  rw [torusVolume4 L]
  exact ENNReal.ofReal_ne_top

def insertUpwardEndpoints {I : Type*} (a : I → T) (η ζ : T) : Option (Option I) → T :=
  unoptionEndpoints (unoptionEndpoints (a, η), ζ)

omit [Fact (0 < L)] in
theorem measurable_insertUpwardEndpoints {I : Type*} :
    Measurable (fun z : (I → T) × T × T ↦ insertUpwardEndpoints z.1 z.2.1 z.2.2) := by
  exact measurable_unoptionEndpoints.comp
    ((measurable_unoptionEndpoints.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))

omit [Fact (0 < L)] in
private theorem endpointWeight_le_insertUpward {I : Type*} [Finite I]
    {r : ℝ} (hr : 0 < r) (P : ℕ) (a : I → T) (η ζ : T) :
    endpointWeight r P a ≤ endpointWeight r P (insertUpwardEndpoints a η ζ) := by
  letI : Fintype I := Fintype.ofFinite I
  have hSubset : Set.range a ⊆ Set.range (insertUpwardEndpoints a η ζ) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨some (some j), rfl⟩
  have hDiam := Metric.diam_mono hSubset (Set.finite_range (insertUpwardEndpoints a η ζ)).isBounded
  unfold endpointWeight spatialWeight
  simp only [Real.rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (div_le_div_of_nonneg_right hDiam hr.le) _) _)

def endpointUpwardSource {I : Type*} (F : (Option (Option I) → T) → ℂ) (H : T → ℂ) (a : I → T) : ℂ :=
  ∫ p : T × T, H (p.1 - p.2) * F (insertUpwardEndpoints a p.1 p.2) ∂μ₂

theorem endpointUpwardSource_measurable {I : Type*} (F : (Option (Option I) → T) → ℂ)
    (H : T → ℂ) (hF : Measurable F) (hH : Measurable H) :
    Measurable (endpointUpwardSource F H) := by
  have hM : Measurable (fun z : (I → T) × T × T ↦
      H (z.2.1 - z.2.2) * F (insertUpwardEndpoints z.1 z.2.1 z.2.2)) :=
    (hH.comp ((measurable_fst.sub measurable_snd).comp measurable_snd)).mul
      (hF.comp measurable_insertUpwardEndpoints)
  exact (hM.stronglyMeasurable.integral_prod_right' (ν := μ₂)).measurable

theorem endpointUpwardSource_stationary {I : Type*} (F : (Option (Option I) → T) → ℂ)
    (H : T → ℂ) (hF : ∀ a z, F (fun j ↦ a + z j) = F z) (a : T) (z : I → T) :
    endpointUpwardSource F H (fun j ↦ a + z j) = endpointUpwardSource F H z := by
  unfold endpointUpwardSource
  rw [← (pairTranslate_preserving a).integral_comp']
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  change H ((a + p.1) - (a + p.2)) *
    F (insertUpwardEndpoints (fun j ↦ a + z j) (a + p.1) (a + p.2)) = _
  have hA : insertUpwardEndpoints (fun j ↦ a + z j) (a + p.1) (a + p.2) =
      fun j ↦ a + insertUpwardEndpoints z p.1 p.2 j := by
    funext j
    rcases j with (_ | _ | j) <;> rfl
  rw [hA, hF, add_sub_add_left_eq_sub]

private theorem lintegral_insertUpward {I : Type*} [Fintype I] (f : (Option (Option I) → T) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ a : I → T, ∫⁻ p : T × T, f (insertUpwardEndpoints a p.1 p.2) ∂μ₂ := by
  rw [lintegral_unoptionEndpoints]
  have hM : Measurable (fun p : (Option I → T) × T ↦ f (unoptionEndpoints p)) :=
    hf.comp measurable_unoptionEndpoints
  rw [lintegral_prod _ hM.aemeasurable]
  simp_rw [lintegral_unoptionEndpoints]
  have hM' : Measurable (fun p : ((I → T) × T) × T ↦ f (insertUpwardEndpoints p.1.1 p.1.2 p.2)) :=
    hf.comp (measurable_insertUpwardEndpoints.comp
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  rw [lintegral_prod _ hM'.lintegral_prod_right.aemeasurable]
  apply lintegral_congr
  intro a
  exact (lintegral_prod _ (hf.comp (measurable_insertUpwardEndpoints.comp
    (measurable_const.prodMk measurable_id))).aemeasurable).symm

private theorem endpointUpwardSource_slice_bound {I : Type*} [Fintype I] {r : ℝ} (hr : 0 < r) (P : ℕ)
    (F : (Option (Option I) → T) → ℂ) (H : T → ℂ) (hF : Measurable F) (hH : Measurable H)
    (K : ℝ≥0∞) (hK : ∀ a, ‖H a‖ₑ ≤ K) (a : I → T) :
    endpointWeight r P a * ‖endpointUpwardSource F H a‖ₑ ≤
      K * ∫⁻ p : T × T, endpointWeight r P (insertUpwardEndpoints a p.1 p.2) *
        ‖F (insertUpwardEndpoints a p.1 p.2)‖ₑ ∂μ₂ := by
  let w := endpointWeight r P a
  let A (p : T × T) := insertUpwardEndpoints a p.1 p.2
  let g (p : T × T) := endpointWeight r P (A p) * ‖F (A p)‖ₑ
  let f (p : T × T) := H (p.1 - p.2) * F (A p)
  have hA : Measurable A := measurable_insertUpwardEndpoints.comp
    (show Measurable (fun p : T × T ↦ (a, p)) from measurable_const.prodMk measurable_id)
  have hg : Measurable g := ((endpointWeight_measurable r P none).comp hA).mul (hF.comp hA).enorm
  have hf : Measurable f := (hH.comp (measurable_fst.sub measurable_snd)).mul (hF.comp hA)
  have hPoint (p : T × T) : w * ‖f p‖ₑ ≤ K * g p := by
    simp only [w, f, g, enorm_mul, A]
    exact (mul_le_mul' (endpointWeight_le_insertUpward hr P a p.1 p.2) (mul_le_mul_right' (hK _) _))
      |>.trans_eq (by ac_rfl)
  calc
    w * ‖∫ p, f p ∂μ₂‖ₑ ≤ w * ∫⁻ p, ‖f p‖ₑ ∂μ₂ :=
      mul_le_mul_left' (enorm_integral_le_lintegral_enorm f) _
    _ = ∫⁻ p, w * ‖f p‖ₑ ∂μ₂ := (lintegral_const_mul w hf.enorm).symm
    _ ≤ ∫⁻ p, K * g p ∂μ₂ := lintegral_mono hPoint
    _ = K * ∫⁻ p, g p ∂μ₂ := lintegral_const_mul K hg

set_option maxHeartbeats 600000 in
/-- The true complete stationary density estimate for the upward source. -/
theorem endpointAnchoredNorm_upward {I : Type*} [Fintype I] (i : I) {r : ℝ}
    (hr : 0 < r) (P : ℕ)
    (F : (Option (Option I) → T) → ℂ) (H : T → ℂ)
    (hF : Measurable F) (hH : Measurable H)
    (hStationary : ∀ a z, F (fun j ↦ a + z j) = F z)
    (K : ℝ≥0∞) (hK : ∀ a, ‖H a‖ₑ ≤ K) :
    endpointAnchoredNorm r P (endpointUpwardSource F H) ≤ K * endpointAnchoredNorm r P F := by
  apply (ENNReal.mul_le_mul_right (haarTotal_ne_zero (L := L)) (haarTotal_ne_top (L := L))).mp
  rw [mul_assoc, endpointAnchoredNorm_mul_volume r P _ (endpointUpwardSource_measurable F H hF hH)
    (endpointUpwardSource_stationary F H hStationary) i, endpointAnchoredNorm_mul_volume r P _ hF hStationary none]
  have hVF : Measurable (fun z ↦ endpointWeight r P z * ‖F z‖ₑ) :=
    (endpointWeight_measurable r P none).mul hF.enorm
  rw [lintegral_insertUpward _ hVF]
  have hW : Measurable (fun z : (I → T) × T × T ↦
      endpointWeight r P (insertUpwardEndpoints z.1 z.2.1 z.2.2) *
        ‖F (insertUpwardEndpoints z.1 z.2.1 z.2.2)‖ₑ) := hVF.comp measurable_insertUpwardEndpoints
  rw [← lintegral_const_mul _ hW.lintegral_prod_right]
  exact lintegral_mono (endpointUpwardSource_slice_bound hr P F H hF hH K hK)

theorem endpointAnchoredNorm_upward_normalized {I : Type*} [Fintype I] (i : I) {r : ℝ}
    (hr : 0 < r) (P k : ℕ)
    (F : (Option (Option I) → T) → ℂ) (H : T → ℂ)
    (hF : Measurable F) (hH : Measurable H)
    (hStationary : ∀ a z, F (fun j ↦ a + z j) = F z)
    (K C : ℝ≥0∞) (hK : ∀ a, ‖H a‖ₑ ≤ K) (hC : ENNReal.ofReal (r ^ 2) * K ≤ C) :
    aritySpatialScale r k * endpointAnchoredNorm r P (endpointUpwardSource F H) ≤
      C * (aritySpatialScale r (k + 1) * endpointAnchoredNorm r P F) :=
  upward_weighted_arity_normalization hr k (endpointAnchoredNorm_upward i hr P F H hF hH hStationary K hK) hC

def endpointBinarySource {I J : Type*} (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ)
    (H : T → ℂ) (z : I ⊕ J → T) : ℂ :=
  ∫ p : T × T, F (unoptionEndpoints (z ∘ Sum.inl, p.1)) * H (p.1 - p.2) *
    G (unoptionEndpoints (z ∘ Sum.inr, p.2)) ∂μ₂

theorem endpointBinarySource_measurable {I J : Type*} (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ)
    (H : T → ℂ) (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) :
    Measurable (endpointBinarySource F G H) := by
  have hl : Measurable (fun z : (I ⊕ J → T) × T × T ↦ unoptionEndpoints (z.1 ∘ Sum.inl, z.2.1)) :=
    measurable_unoptionEndpoints.comp ((measurable_pi_lambda _ fun j ↦
      (measurable_pi_apply (Sum.inl j)).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hr : Measurable (fun z : (I ⊕ J → T) × T × T ↦ unoptionEndpoints (z.1 ∘ Sum.inr, z.2.2)) :=
    measurable_unoptionEndpoints.comp ((measurable_pi_lambda _ fun j ↦
      (measurable_pi_apply (Sum.inr j)).comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hM : Measurable (fun z : (I ⊕ J → T) × T × T ↦
      F (unoptionEndpoints (z.1 ∘ Sum.inl, z.2.1)) * H (z.2.1 - z.2.2) *
        G (unoptionEndpoints (z.1 ∘ Sum.inr, z.2.2))) :=
    ((hF.comp hl).mul (hH.comp ((measurable_fst.sub measurable_snd).comp measurable_snd))).mul (hG.comp hr)
  exact (hM.stronglyMeasurable.integral_prod_right' (ν := μ₂)).measurable

omit [Fact (0 < L)] in
private theorem translate_unoption {I : Type*} (a : T) (u : I → T) (d : T) :
    unoptionEndpoints ((fun j ↦ a + u j), a + d) = fun j ↦ a + unoptionEndpoints (u, d) j := by
  funext j
  cases j <;> rfl

theorem endpointBinarySource_stationary {I J : Type*} (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ)
    (H : T → ℂ) (hF : ∀ a z, F (fun j ↦ a + z j) = F z)
    (hG : ∀ a z, G (fun j ↦ a + z j) = G z) (a : T) (z : I ⊕ J → T) :
    endpointBinarySource F G H (fun j ↦ a + z j) = endpointBinarySource F G H z := by
  unfold endpointBinarySource
  rw [← (pairTranslate_preserving a).integral_comp']
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  change F (unoptionEndpoints ((fun j ↦ a + z j) ∘ Sum.inl, a + p.1)) * H ((a + p.1) - (a + p.2)) *
    G (unoptionEndpoints ((fun j ↦ a + z j) ∘ Sum.inr, a + p.2)) = _
  rw [show (fun j ↦ a + z j) ∘ Sum.inl = (fun j ↦ a + (z ∘ Sum.inl) j) from rfl,
    show (fun j ↦ a + z j) ∘ Sum.inr = (fun j ↦ a + (z ∘ Sum.inr) j) from rfl,
    translate_unoption a (z ∘ Sum.inl) p.1, translate_unoption a (z ∘ Sum.inr) p.2,
    hF, hG, add_sub_add_left_eq_sub]

private theorem lintegral_joinEndpoints {I J : Type*} [Fintype I] [Fintype J] (f : (I ⊕ J → T) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ a : I → T, ∫⁻ b : J → T, f (Sum.elim a b) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J ↦ T)).symm
  have he : MeasurePreserving e ((volume : Measure (I → T)).prod (volume : Measure (J → T))) volume :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J ↦ haar)
  exact (MeasurePreserving.lintegral_map_equiv f e he).trans
    (lintegral_prod (fun p ↦ f (e p)) (hf.comp e.measurable).aemeasurable)

omit [Fact (0 < L)] in
private theorem range_unoptionEndpoints {I : Type*} (u : I → T) (x : T) :
    Set.range (unoptionEndpoints (u, x)) = insert x (Set.range u) := by
  ext t
  constructor
  · rintro ⟨(_ | j), rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_range_self j)
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some j, rfl⟩

private theorem endpointWeight_le_binary {I J : Type*} [Finite I] [Finite J]
    {r : ℝ} (hr : 0 < r) (P : ℕ) (a : I → T) (b : J → T) (η ζ : T) :
    endpointWeight r P (Sum.elim a b) ≤ endpointWeight r P (unoptionEndpoints (a, η)) *
      compactTorusHeatWeight L r P (η - ζ) * endpointWeight r P (unoptionEndpoints (b, ζ)) := by
  have hR : Set.range (Sum.elim a b) = Set.range a ∪ Set.range b := by
    ext t
    constructor
    · rintro ⟨(i | j), rfl⟩
      · exact Or.inl (mem_range_self i)
      · exact Or.inr (mem_range_self j)
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  unfold endpointWeight
  rw [hR, range_unoptionEndpoints, range_unoptionEndpoints]
  refine (spatialWeight_binary_bound (Nat.cast_nonneg P) hr (Set.range a) (Set.range b) η ζ
    (Set.finite_range a).isBounded (Set.finite_range b).isBounded).trans ?_
  have hD : dist η ζ = dist (η - ζ) 0 := by
    rw [dist_eq_norm, dist_eq_norm, sub_zero]
  rw [hD]
  exact mul_le_mul_right' (mul_le_mul_left' (compactTorusHeatWeight_dominates_metric_radius hr P _) _) _

set_option maxHeartbeats 600000 in
/-- The stationary binary contraction estimates both complete daughter
endpoint families, with precisely one weighted connector row. -/
theorem endpointAnchoredNorm_binary {I J : Type*} [Fintype I] [Fintype J] (i : I) {r : ℝ} (hr : 0 < r)
    (P : ℕ) (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ) (H : T → ℂ)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (hFS : ∀ a z, F (fun j ↦ a + z j) = F z) (hGS : ∀ a z, G (fun j ↦ a + z j) = G z)
    (hI : ∀ a b, Integrable (fun p : T × T ↦ F (unoptionEndpoints (a, p.1)) * H (p.1 - p.2) *
      G (unoptionEndpoints (b, p.2))) μ₂) :
    endpointAnchoredNorm r P (endpointBinarySource F G H) ≤
      (∫⁻ d : T, compactTorusHeatWeight L r P d * ‖H d‖ₑ) *
        endpointAnchoredNorm r P F * endpointAnchoredNorm r P G := by
  let K := ∫⁻ d : T, compactTorusHeatWeight L r P d * ‖H d‖ₑ
  let f (z : Option I → T) := endpointWeight r P z * ‖F z‖ₑ
  have hf : Measurable f := (endpointWeight_measurable r P none).mul hF.enorm
  have hFMass : (∫⁻ a : I → T, ∫⁻ η : T, f (unoptionEndpoints (a, η))) =
      endpointAnchoredNorm r P F * haar (Set.univ : Set T) := by
    rw [← lintegral_prod (fun p ↦ f (unoptionEndpoints p)) (hf.comp measurable_unoptionEndpoints).aemeasurable,
      ← lintegral_unoptionEndpoints]
    exact (endpointAnchoredNorm_mul_volume r P F hF hFS none).symm
  have hGSlice (ζ : T) : (∫⁻ b : J → T, endpointWeight r P (unoptionEndpoints (b, ζ)) *
      ‖G (unoptionEndpoints (b, ζ))‖ₑ) ≤ endpointAnchoredNorm r P G := by
    rw [← endpointAnchoredSlice_none]
    exact endpointAnchoredSlice_le r P G none ζ
  have hW (η : T) : (∫⁻ ζ : T, compactTorusHeatWeight L r P (η - ζ) * ‖H (η - ζ)‖ₑ) ≤ K :=
    le_of_eq (lintegral_sub_left_eq_self (μ := haar) (fun d ↦ compactTorusHeatWeight L r P d * ‖H d‖ₑ) η)
  apply (ENNReal.mul_le_mul_right (haarTotal_ne_zero (L := L)) (haarTotal_ne_top (L := L))).mp
  rw [endpointAnchoredNorm_mul_volume r P _ (endpointBinarySource_measurable F G H hF hG hH)
    (endpointBinarySource_stationary F G H hFS hGS) (Sum.inl i)]
  have hOut : Measurable (fun z ↦ endpointWeight r P z * ‖endpointBinarySource F G H z‖ₑ) :=
    (endpointWeight_measurable r P (Sum.inl i)).mul (endpointBinarySource_measurable F G H hF hG hH).enorm
  rw [lintegral_joinEndpoints _ hOut]
  have hFM : Measurable (fun p : (I → T) × T ↦ F (unoptionEndpoints p)) :=
    hF.comp measurable_unoptionEndpoints
  have hGM : Measurable (fun p : T × (J → T) ↦ G (unoptionEndpoints (p.2, p.1))) :=
    hG.comp (measurable_unoptionEndpoints.comp measurable_swap)
  have hwF : Measurable (fun p : (I → T) × T ↦ endpointWeight r P (unoptionEndpoints p)) :=
    (endpointWeight_measurable r P none).comp measurable_unoptionEndpoints
  have hwG : Measurable (fun p : T × (J → T) ↦ endpointWeight r P (unoptionEndpoints (p.2, p.1))) :=
    (endpointWeight_measurable r P none).comp (measurable_unoptionEndpoints.comp measurable_swap)
  have hRes := binary_weighted_product_integral_left (volume : Measure (I → T)) (volume : Measure (J → T)) haar haar
    (fun a η ↦ F (unoptionEndpoints (a, η))) (fun η ζ ↦ H (η - ζ)) (fun ζ b ↦ G (unoptionEndpoints (b, ζ)))
    (fun a b ↦ endpointWeight r P (Sum.elim a b))
    (fun a η ↦ endpointWeight r P (unoptionEndpoints (a, η))) (fun η ζ ↦ compactTorusHeatWeight L r P (η - ζ))
    (fun ζ b ↦ endpointWeight r P (unoptionEndpoints (b, ζ))) hFM
    (hH.comp (measurable_fst.sub measurable_snd)) hGM hwF
    ((compactTorusHeatWeight_measurable L r P).comp (measurable_fst.sub measurable_snd)) hwG
    (fun a b η ζ ↦ endpointWeight_le_binary hr P a b η ζ) K (endpointAnchoredNorm r P G) hW hGSlice hI
  change (∫⁻ a, ∫⁻ b, endpointWeight r P (Sum.elim a b) * ‖endpointBinarySource F G H (Sum.elim a b)‖ₑ) ≤ _
  change _ ≤ (K * endpointAnchoredNorm r P F * endpointAnchoredNorm r P G) * haar univ
  exact hRes.trans_eq (by change K * _ * (∫⁻ a, ∫⁻ η, f (unoptionEndpoints (a, η))) = _; rw [hFMass]; ac_rfl)

theorem endpointAnchoredNorm_binary_normalized {I J : Type*} [Fintype I] [Fintype J] (i : I) {r : ℝ}
    (hr : 0 < r) (P : ℕ) {k a b : ℕ} (hab : a + b = k + 1)
    (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ) (H : T → ℂ)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (hFS : ∀ a z, F (fun j ↦ a + z j) = F z) (hGS : ∀ a z, G (fun j ↦ a + z j) = G z)
    (hI : ∀ x y, Integrable (fun p : T × T ↦ F (unoptionEndpoints (x, p.1)) * H (p.1 - p.2) *
      G (unoptionEndpoints (y, p.2))) μ₂)
    (C : ℝ≥0∞) (hC : ENNReal.ofReal (r⁻¹ ^ 2) *
      (∫⁻ d : T, compactTorusHeatWeight L r P d * ‖H d‖ₑ) ≤ C) :
    aritySpatialScale r k * endpointAnchoredNorm r P (endpointBinarySource F G H) ≤
      C * (aritySpatialScale r a * endpointAnchoredNorm r P F) *
        (aritySpatialScale r b * endpointAnchoredNorm r P G) :=
  binary_weighted_arity_normalization hr hab
    (endpointAnchoredNorm_binary i hr P F G H hF hG hH hFS hGS hI) hC

end PAM4D
