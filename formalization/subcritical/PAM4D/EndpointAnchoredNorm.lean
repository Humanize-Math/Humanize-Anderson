import PAM4D.ExteriorAnchoredContraction

/-!
# Complete Haar endpoint norms

Fix one physical endpoint and integrate all other coordinates against the
product Haar measure. This is the density version of the anchored norm.
-/

open Function MeasureTheory Set
open scoped Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

abbrev OtherEndpoint {I : Type*} (i : I) := { j : I // j ≠ i }

omit [Fact (0 < L)] in
def fillEndpoint {I : Type*} (i : I) (x : PAMTorus L)
    (z : OtherEndpoint i → PAMTorus L) (j : I) : PAMTorus L :=
  if h : j = i then x else z ⟨j, h⟩

omit [Fact (0 < L)] in
@[simp] theorem fillEndpoint_self {I : Type*} (i : I) (x : PAMTorus L)
    (z : OtherEndpoint i → PAMTorus L) : fillEndpoint i x z i = x := dif_pos rfl

omit [Fact (0 < L)] in
@[simp] theorem fillEndpoint_other {I : Type*} (i : I) (x : PAMTorus L)
    (z : OtherEndpoint i → PAMTorus L) (j : OtherEndpoint i) :
    fillEndpoint i x z j = z j := dif_neg j.property

omit [Fact (0 < L)] in
theorem continuous_fillEndpoint {I : Type*} (i : I) :
    Continuous (fun p : PAMTorus L × (OtherEndpoint i → PAMTorus L) ↦ fillEndpoint i p.1 p.2) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simpa only [h, fillEndpoint_self] using (continuous_fst (X := PAMTorus L)
      (Y := OtherEndpoint i → PAMTorus L))
  · have hcont := (continuous_apply (⟨j, h⟩ : OtherEndpoint i)).comp
        (continuous_snd : Continuous (Prod.snd : PAMTorus L × (OtherEndpoint i → PAMTorus L) →
          (OtherEndpoint i → PAMTorus L)))
    simpa only [fillEndpoint, dif_neg h] using hcont

omit [Fact (0 < L)] in
theorem measurable_fillEndpoint {I : Type*} (i : I) :
    Measurable (fun p : PAMTorus L × (OtherEndpoint i → PAMTorus L) ↦ fillEndpoint i p.1 p.2) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · simpa only [h, fillEndpoint_self] using (measurable_fst (α := PAMTorus L)
      (β := OtherEndpoint i → PAMTorus L))
  · have hm := (measurable_pi_apply (⟨j, h⟩ : OtherEndpoint i)).comp
        (measurable_snd : Measurable (Prod.snd : PAMTorus L × (OtherEndpoint i → PAMTorus L) →
          (OtherEndpoint i → PAMTorus L)))
    simpa only [fillEndpoint, dif_neg h] using hm

def endpointWeight (r : ℝ) (P : ℕ) {I : Type*} (z : I → PAMTorus L) : ℝ≥0∞ :=
  spatialWeight P r (Metric.diam (Set.range z))

omit [Fact (0 < L)] in
theorem endpointWeight_eq_relative {I : Type*} (r : ℝ) (P : ℕ) (i : I) (z : I → PAMTorus L) :
    endpointWeight r P z = relativeEndpointWeight r P (fun j : OtherEndpoint i ↦ z j - z i) := by
  have hShift : Isometry (fun x : PAMTorus L ↦ x - z i) := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  have hRange : (fun x : PAMTorus L ↦ x - z i) '' Set.range z =
      insert 0 (Set.range (fun j : OtherEndpoint i ↦ z j - z i)) := by
    ext t
    rw [← Set.range_comp]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · simp [hj]
      · exact mem_insert_of_mem _ ⟨⟨j, hj⟩, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨i, sub_self _⟩
      · exact ⟨j, rfl⟩
  unfold endpointWeight relativeEndpointWeight
  rw [← hRange, hShift.diam_image]

theorem endpointWeight_measurable {I : Type*} [Finite I] (r : ℝ) (P : ℕ) (i : I) :
    Measurable (endpointWeight (L := L) r P (I := I)) := by
  change Measurable (fun z : I → PAMTorus L ↦ endpointWeight r P z)
  simp_rw [endpointWeight_eq_relative r P i]
  exact (relativeEndpointWeight_measurable r P).comp (measurable_pi_lambda _ fun j ↦
    (measurable_pi_apply (j : I)).sub (measurable_pi_apply i))

def endpointAnchoredSlice {I : Type*} [Fintype I] (r : ℝ) (P : ℕ)
    (F : (I → PAMTorus L) → ℂ) (i : I) (x : PAMTorus L) : ℝ≥0∞ :=
  ∫⁻ z : OtherEndpoint i → PAMTorus L,
    endpointWeight r P (fillEndpoint i x z) * ‖F (fillEndpoint i x z)‖ₑ

def endpointAnchoredNorm {I : Type*} [Fintype I] (r : ℝ) (P : ℕ)
    (F : (I → PAMTorus L) → ℂ) : ℝ≥0∞ :=
  ⨆ (i : I) (x : PAMTorus L), endpointAnchoredSlice r P F i x

theorem endpointAnchoredSlice_le {I : Type*} [Fintype I] (r : ℝ) (P : ℕ)
    (F : (I → PAMTorus L) → ℂ) (i : I) (x : PAMTorus L) :
    endpointAnchoredSlice r P F i x ≤ endpointAnchoredNorm r P F :=
  (le_iSup (endpointAnchoredSlice r P F i) x).trans
    (le_iSup (fun j ↦ ⨆ y, endpointAnchoredSlice r P F j y) i)

theorem endpointAnchoredSlice_eq_relative {I : Type*} [Fintype I] (r : ℝ) (P : ℕ)
    (F : (I → PAMTorus L) → ℂ) (hF : Measurable F)
    (hStationary : ∀ a z, F (fun j ↦ a + z j) = F z) (i : I) (x : PAMTorus L) :
    endpointAnchoredSlice r P F i x =
      ∫⁻ z : OtherEndpoint i → PAMTorus L, relativeEndpointWeight r P z * ‖F (fillEndpoint i 0 z)‖ₑ := by
  let g (z : OtherEndpoint i → PAMTorus L) := endpointWeight r P (fillEndpoint i x z) * ‖F (fillEndpoint i x z)‖ₑ
  have hφ : Measurable (fun z : OtherEndpoint i → PAMTorus L ↦ fillEndpoint i x z) :=
    (measurable_fillEndpoint i).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable g := ((endpointWeight_measurable r P i).comp hφ).mul (hF.comp hφ).enorm
  have hPres : MeasurePreserving (MeasurableEquiv.addLeft (fun _ : OtherEndpoint i ↦ x)) :=
    volume_preserving_pi (fun _ ↦ measurePreserving_add_left volume x)
  change (∫⁻ z, g z) = _
  rw [← hPres.lintegral_comp hg]
  apply lintegral_congr
  intro z
  have hAdd : fillEndpoint i x (fun j ↦ x + z j) = fun j ↦ x + fillEndpoint i 0 z j := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp only [fillEndpoint, dif_neg hj]
  change g (fun j ↦ x + z j) = _
  unfold g
  rw [endpointWeight_eq_relative r P i, hAdd, hStationary]
  have hz : (fun j : OtherEndpoint i ↦ (x + fillEndpoint i 0 z j) -
      (x + fillEndpoint i 0 z i)) = z := by
    funext j
    simp
  rw [hz]

def unoptionEndpoints {I : Type*} (p : (I → PAMTorus L) × PAMTorus L) : Option I → PAMTorus L :=
  fun j ↦ j.elim p.2 p.1

omit [Fact (0 < L)] in
theorem continuous_unoptionEndpoints {I : Type*} :
    Continuous (unoptionEndpoints (L := L) (I := I)) := by
  apply continuous_pi
  intro j
  cases j with
  | none => exact continuous_snd
  | some j =>
      change Continuous (fun p : (I → PAMTorus L) × PAMTorus L ↦ p.1 j)
      exact (continuous_apply j).comp continuous_fst

omit [Fact (0 < L)] in
theorem measurable_unoptionEndpoints {I : Type*} :
    Measurable (unoptionEndpoints (L := L) (I := I)) := by
  apply measurable_pi_lambda
  intro j
  cases j with
  | none => exact measurable_snd
  | some j =>
      change Measurable (fun p : (I → PAMTorus L) × PAMTorus L ↦ p.1 j)
      exact (measurable_pi_apply j).comp measurable_fst

theorem lintegral_unoptionEndpoints {I : Type*} [Fintype I] (f : (Option I → PAMTorus L) → ℝ≥0∞) :
    (∫⁻ z, f z) = ∫⁻ p, f (unoptionEndpoints p)
      ∂((volume : Measure (I → PAMTorus L)).prod volume) := by
  let e : ((I → PAMTorus L) × PAMTorus L) ≃ᵐ (Option I → PAMTorus L) :=
    { toFun := unoptionEndpoints
      invFun := fun f ↦ (fun j ↦ f (some j), f none)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun j ↦ by cases j <;> rfl
      measurable_toFun := measurable_unoptionEndpoints
      measurable_invFun :=
        (measurable_pi_lambda _ fun j : I ↦ measurable_pi_apply (some j)).prodMk (measurable_pi_apply none) }
  have he : MeasurePreserving e ((volume : Measure (I → PAMTorus L)).prod volume) volume := by
    refine ⟨e.measurable, ?_⟩
    refine (Measure.pi_eq (fun s _ ↦ ?_)).symm
    have hPre : e ⁻¹' Set.pi univ s = (Set.pi univ (fun j ↦ s (some j))) ×ˢ s none := by
      ext p
      simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
      refine ⟨fun h ↦ ⟨fun j ↦ h (some j), h none⟩, ?_⟩
      rintro ⟨hs, hn⟩ (_ | j)
      · exact hn
      · exact hs j
    rw [e.measurableEmbedding.map_apply, hPre, Measure.prod_prod]
    change (Measure.pi (fun _ : I ↦ (volume : Measure (PAMTorus L)))) (Set.pi univ (fun j ↦ s (some j))) *
      volume (s none) = ∏ j, volume (s j)
    rw [Measure.pi_pi, Fintype.prod_option, mul_comm]
  exact MeasurePreserving.lintegral_map_equiv f e he

theorem lintegral_fillEndpoint {I : Type*} [Fintype I] (i : I)
    (f : (I → PAMTorus L) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ x : PAMTorus L, ∫⁻ z : OtherEndpoint i → PAMTorus L, f (fillEndpoint i x z) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : I ↦ PAMTorus L) (Equiv.optionSubtypeNe i)
  have hE := volume_measurePreserving_piCongrLeft (fun _ : I ↦ PAMTorus L) (Equiv.optionSubtypeNe i)
  rw [MeasurePreserving.lintegral_map_equiv f E hE, lintegral_unoptionEndpoints]
  have hFill (p : (OtherEndpoint i → PAMTorus L) × PAMTorus L) :
      E (unoptionEndpoints p) = fillEndpoint i p.2 p.1 := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa only [Equiv.optionSubtypeNe_none, fillEndpoint_self] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I ↦ PAMTorus L)
          (Equiv.optionSubtypeNe i) (unoptionEndpoints p) none)
    · simpa only [Equiv.optionSubtypeNe_some, fillEndpoint, dif_neg hj, unoptionEndpoints] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I ↦ PAMTorus L)
          (Equiv.optionSubtypeNe i) (unoptionEndpoints p) (some ⟨j, hj⟩))
  simp_rw [hFill]
  have hM : Measurable (fun p : (OtherEndpoint i → PAMTorus L) × PAMTorus L ↦ f (fillEndpoint i p.2 p.1)) :=
    hf.comp ((measurable_fillEndpoint i).comp (measurable_snd.prodMk measurable_fst))
  rw [lintegral_prod_symm _ hM.aemeasurable]

/-- In the stationary case one arbitrary endpoint suffices. Keeping the
anchor free recovers precisely one Haar volume, which cancels on both sides. -/
theorem endpointAnchoredSlice_eq_of_stationary {I : Type*} [Fintype I] (r : ℝ) (P : ℕ)
    (F : (I → PAMTorus L) → ℂ) (hF : Measurable F)
    (hStationary : ∀ a z, F (fun j ↦ a + z j) = F z)
    (i j : I) (x y : PAMTorus L) :
    endpointAnchoredSlice r P F i x = endpointAnchoredSlice r P F j y := by
  let f (z : I → PAMTorus L) := endpointWeight r P z * ‖F z‖ₑ
  have hf : Measurable f := (endpointWeight_measurable r P i).mul hF.enorm
  have hMass (k : I) (a : PAMTorus L) :
      ∫⁻ z, f z = endpointAnchoredSlice r P F k a * volume (Set.univ : Set (PAMTorus L)) := by
    rw [lintegral_fillEndpoint k f hf]
    change (∫⁻ b : PAMTorus L, endpointAnchoredSlice r P F k b) = _
    have hConst (b : PAMTorus L) : endpointAnchoredSlice r P F k b = endpointAnchoredSlice r P F k a :=
      (endpointAnchoredSlice_eq_relative r P F hF hStationary k b).trans
        (endpointAnchoredSlice_eq_relative r P F hF hStationary k a).symm
    simp only [hConst, lintegral_const]
  have hVol := torusVolume4 L
  have hPos : (volume (Set.univ : Set (PAMTorus L))) ≠ 0 := by
    rw [hVol]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (Fact.out : 0 < L) 4))
  have hFinite : (volume (Set.univ : Set (PAMTorus L))) ≠ ⊤ := by
    rw [hVol]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.mul_left_inj hPos hFinite).mp ((hMass i x).symm.trans (hMass j y))

theorem endpointAnchoredNorm_eq_relative {I : Type*} [Fintype I] (r : ℝ) (P : ℕ)
    (F : (I → PAMTorus L) → ℂ) (hF : Measurable F)
    (hStationary : ∀ a z, F (fun j ↦ a + z j) = F z) (i : I) :
    endpointAnchoredNorm r P F =
      ∫⁻ z : OtherEndpoint i → PAMTorus L, relativeEndpointWeight r P z * ‖F (fillEndpoint i 0 z)‖ₑ := by
  rw [← endpointAnchoredSlice_eq_relative r P F hF hStationary i 0]
  apply le_antisymm ?_ (endpointAnchoredSlice_le r P F i 0)
  apply iSup_le
  intro j
  apply iSup_le
  intro x
  exact (endpointAnchoredSlice_eq_of_stationary r P F hF hStationary j i x 0).le

theorem endpointAnchoredNorm_mul_volume {I : Type*} [Fintype I] (r : ℝ) (P : ℕ)
    (F : (I → PAMTorus L) → ℂ) (hF : Measurable F)
    (hStationary : ∀ a z, F (fun j ↦ a + z j) = F z) (i : I) :
    endpointAnchoredNorm r P F * volume (Set.univ : Set (PAMTorus L)) =
      ∫⁻ z, endpointWeight r P z * ‖F z‖ₑ := by
  let f (z : I → PAMTorus L) := endpointWeight r P z * ‖F z‖ₑ
  have hf : Measurable f := (endpointWeight_measurable r P i).mul hF.enorm
  change _ = ∫⁻ z, f z
  rw [lintegral_fillEndpoint i f hf]
  have h (x : PAMTorus L) : (∫⁻ z, f (fillEndpoint i x z)) = endpointAnchoredNorm r P F :=
    (endpointAnchoredSlice_eq_relative r P F hF hStationary i x).trans
      (endpointAnchoredNorm_eq_relative r P F hF hStationary i).symm
  simp only [h, lintegral_const]

theorem endpointAnchoredSlice_none {I : Type*} [Fintype I] (r : ℝ) (P : ℕ)
    (F : (Option I → PAMTorus L) → ℂ) (x : PAMTorus L) :
    endpointAnchoredSlice r P F none x =
      ∫⁻ z : I → PAMTorus L, endpointWeight r P (unoptionEndpoints (z, x)) * ‖F (unoptionEndpoints (z, x))‖ₑ := by
  letI : DecidablePred (fun j : Option I ↦ j ≠ none) := fun j ↦ @instDecidableNot _ (Classical.propDecidable _)
  let e : I ≃ OtherEndpoint (none : Option I) :=
    { toFun := fun j ↦ ⟨some j, Option.some_ne_none j⟩
      invFun := fun j ↦ j.val.get (Option.isSome_iff_ne_none.mpr j.property)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨j, hj⟩ ↦ by cases j with
        | none => exact (hj rfl).elim
        | some j => rfl }
  let E := MeasurableEquiv.piCongrLeft (fun _ : OtherEndpoint (none : Option I) ↦ PAMTorus L) e
  have hE := volume_measurePreserving_piCongrLeft (fun _ : OtherEndpoint (none : Option I) ↦ PAMTorus L) e
  let g (z : OtherEndpoint (none : Option I) → PAMTorus L) :=
    endpointWeight r P (fillEndpoint none x z) * ‖F (fillEndpoint none x z)‖ₑ
  unfold endpointAnchoredSlice
  refine (MeasurePreserving.lintegral_map_equiv g E hE).trans ?_
  apply lintegral_congr
  intro z
  have h (j : Option I) : fillEndpoint none x (E z) j = unoptionEndpoints (z, x) j := by
    cases j with
    | none => exact fillEndpoint_self _ _ _
    | some j =>
        change fillEndpoint none x (E z) (e j) = z j
        rw [fillEndpoint_other]
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ PAMTorus L) e z j
  dsimp only [g]
  rw [funext h]

end PAM4D
