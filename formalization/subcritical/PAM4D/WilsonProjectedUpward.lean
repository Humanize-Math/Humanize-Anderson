import PAM4D.WilsonLowDiagonalCancellation
import PAM4D.WilsonMovingDensityContinuity

/-!
# Complementary part of the mean upward contraction
-/

open Function MeasureTheory Finset Set
open scoped BigOperators Classical ContinuousMap ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "μ₂" => (Measure.prod (volume : Measure T) volume)

theorem continuous_parametric_integral_mul_bounded {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [CompactSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν] {f : Y × Z → ℂ} (hC : Continuous f)
    {h : Z → ℂ} (hM : Measurable h) {B : ℝ} (hB : 0 ≤ B) (hHB : ∀ z, ‖h z‖ ≤ B) :
    Continuous (fun y ↦ ∫ z, h z * f (y,z) ∂ν) := by
  have hInt (g : C(Z,ℂ)) : Integrable (fun z ↦ h z * g z) ν :=
    (integrable_const (B * ‖g‖)).mono' (hM.mul g.continuous.measurable).aestronglyMeasurable
      (.of_forall fun z ↦ by rw [norm_mul]; exact mul_le_mul (hHB _) (g.norm_coe_le_norm _) (norm_nonneg _) hB)
  let Λ : C(Z,ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun g ↦ ∫ z, h z * g z ∂ν
      map_add' := fun g j ↦ by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (hInt g) (hInt j)
      map_smul' := fun a g ↦ by
        simp only [ContinuousMap.smul_apply, mul_smul_comm, integral_smul, RingHom.id_apply] }
  have hΛ (g : C(Z,ℂ)) : ‖Λ g‖ ≤ (ν.real univ * B) * ‖g‖ := by
    change ‖∫ z, h z * g z ∂ν‖ ≤ _
    refine (norm_integral_le_of_norm_le (f := fun z : Z ↦ h z * g z)
      (integrable_const (μ := ν) (B * ‖g‖)) (.of_forall fun z ↦ ?_)).trans_eq ?_
    · rw [norm_mul]
      exact mul_le_mul (hHB _) (g.norm_coe_le_norm _) (norm_nonneg _) hB
    · rw [integral_const, smul_eq_mul]
      ring
  let K := Λ.mkContinuous (ν.real univ * B) hΛ
  let g (y : Y) : C(Z,ℂ) := ⟨fun z ↦ f (y,z), hC.comp (continuous_const.prodMk continuous_id)⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g hC
  change Continuous (K ∘ g)
  exact K.continuous.comp hg

theorem endpointUpwardSource_continuous {I : Type*} [Fintype I]
    (F : (Option (Option I) → T) → ℂ) (H : T → ℂ) (hF : Continuous F) (hH : Measurable H)
    {B : ℝ} (hB : 0 ≤ B) (hHB : ∀ a, ‖H a‖ ≤ B) :
    Continuous (endpointUpwardSource F H) := by
  let Z := T × T
  let Y := I → T
  let f (z : Y × Z) := F (insertUpwardEndpoints z.1 z.2.1 z.2.2)
  have hC : Continuous f := by
    refine hF.comp (continuous_pi fun j ↦ ?_)
    rcases j with (_ | _ | j)
    · change Continuous (fun z : Y × Z ↦ z.2.2)
      exact continuous_snd.comp continuous_snd
    · change Continuous (fun z : Y × Z ↦ z.2.1)
      exact continuous_fst.comp continuous_snd
    · change Continuous (fun z : Y × Z ↦ z.1 j)
      exact (continuous_apply j).comp continuous_fst
  let h (z : Z) := H (z.1 - z.2)
  have hM : Measurable h := hH.comp (measurable_fst.sub measurable_snd)
  exact continuous_parametric_integral_mul_bounded μ₂ hC hM hB (fun z ↦ hHB _)

theorem endpointBinarySource_continuous {I J : Type*} [Fintype I] [Fintype J]
    (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ) (H : T → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hH : Measurable H)
    {B : ℝ} (hB : 0 ≤ B) (hHB : ∀ a, ‖H a‖ ≤ B) :
    Continuous (endpointBinarySource F G H) := by
  let Z := T × T
  let Y := I ⊕ J → T
  let h (z : Z) := H (z.1-z.2)
  let l (q : Y × Z) := unoptionEndpoints (q.1 ∘ Sum.inl, q.2.1)
  let r (q : Y × Z) := unoptionEndpoints (q.1 ∘ Sum.inr, q.2.2)
  have hl : Continuous l := continuous_unoptionEndpoints.comp
    ((continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hr : Continuous r := continuous_unoptionEndpoints.comp
    ((continuous_pi fun j ↦ (continuous_apply (Sum.inr j)).comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  let f (q : Y × Z) := F (l q) * G (r q)
  have hf : Continuous f := (hF.comp hl).mul (hG.comp hr)
  have hM : Measurable h := hH.comp (measurable_fst.sub measurable_snd)
  refine (continuous_parametric_integral_mul_bounded μ₂ hf hM hB (fun z ↦ hHB _)).congr ?_
  intro z
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  dsimp [endpointBinarySource, h, f, l, r]
  ac_rfl

theorem wilsonFullHeatDiagonal_continuous {I : Type*} [Fintype I] {τ : ℝ} (hτ : 0 < τ) :
    Continuous (wilsonFullHeatDiagonal (L := L) (I := I) τ) := by
  have hp := uvCompactTorusHeat4_continuous (L := L) hτ
  have h : Continuous (fun q : (I → T) × T ↦ ∏ j, (compactTorusHeat4 L τ (q.1 j - q.2) : ℂ)) :=
    continuous_finset_prod _ (fun j _ ↦
      (Complex.continuous_ofReal.comp hp).comp (((continuous_apply j).comp continuous_fst).sub continuous_snd))
  simpa only [wilsonFullHeatDiagonal, Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := (volume : Measure T)) h isCompact_univ)

theorem wilsonFullHeatDiagonal_stationary {I : Type*} [Fintype I] (τ : ℝ) (a : T) (z : I → T) :
    wilsonFullHeatDiagonal τ (fun j ↦ a + z j) = wilsonFullHeatDiagonal τ z := by
  unfold wilsonFullHeatDiagonal
  have ha : MeasurePreserving (MeasurableEquiv.addLeft a) (volume : Measure T) volume :=
    measurePreserving_add_left volume a
  rw [← ha.integral_comp']
  apply integral_congr_ae
  refine .of_forall fun w ↦ ?_
  change (∏ j, (compactTorusHeat4 L τ ((a + z j) - (a + w)) : ℂ)) = _
  simp only [add_sub_add_left_eq_sub]

set_option maxHeartbeats 650000 in
theorem wilsonFullHeatDiagonal_relative_ofEquiv {I : Type*} [Fintype I] {n : ℕ}
    (e : Fin (n + 1) ≃ I) (τ : ℝ) :
    wilsonEndpointRelativeProfile (L := L) e (wilsonFullHeatDiagonal (L := L) (I := I) τ) =
      fun z : Fin n → T ↦ (compactDiagonalProfile4 L τ z : ℂ) := by
  funext z
  have h : wilsonEndpointRelativeProfile e (wilsonFullHeatDiagonal (L := L) τ) z =
      wilsonFullHeatDiagonal (I := Fin (n + 1)) τ (Fin.cons 0 z) := by
    unfold wilsonEndpointRelativeProfile wilsonFullHeatDiagonal
    apply integral_congr_ae
    refine .of_forall fun a ↦ ?_
    let f (j : Fin (n+1)) := (compactTorusHeat4 L τ ((Fin.cons (α := fun _ : Fin (n+1) ↦ T) 0 z) j - a) : ℂ)
    change (∏ i : I, f (e.symm i)) = ∏ j, f j
    exact e.symm.prod_comp f
  exact h.trans (wilsonFullHeatDiagonal_relative (L := L) τ z)

theorem wilsonEndpointRelativeProfile_zeroMass_eq {I : Type*} [Fintype I] {n : ℕ}
    (e : Fin (n + 1) ≃ I) (τ : ℝ) (F : (I → T) → ℂ) :
    let b := ∫ z, wilsonEndpointRelativeProfile e F z
    wilsonEndpointRelativeProfile e (fun z ↦ F z - b * wilsonFullHeatDiagonal τ z) =
      wilsonRelativeZeroMass τ (wilsonEndpointRelativeProfile e F) := by
  intro b
  have hD := congrFun (wilsonFullHeatDiagonal_relative_ofEquiv (L := L) e τ)
  funext z
  change wilsonEndpointRelativeProfile e F z - b * wilsonEndpointRelativeProfile e (wilsonFullHeatDiagonal τ) z = _
  rw [hD]
  rfl

theorem wilsonRelativeZeroMass_add {n : ℕ} (τ : ℝ) {f g : (Fin n → T) → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    wilsonRelativeZeroMass τ (fun z ↦ f z + g z) =
      fun z ↦ wilsonRelativeZeroMass τ f z + wilsonRelativeZeroMass τ g z := by
  funext z
  simp only [wilsonRelativeZeroMass, compactDiagonalProjection4, integral_add hf hg]
  ring

set_option maxHeartbeats 850000 in
theorem wilsonEndpointUpward_zeroMass_eq {I : Type*} [Fintype I] {n m : ℕ}
    (e : Fin (n + 1) ≃ I) (e' : Fin (m + 1) ≃ Option (Option I)) {τ : ℝ} (hτ : 0 < τ)
    (F : (Option (Option I) → T) → ℂ) (H : T → ℂ) (hF : Continuous F) (hH : Measurable H)
    {B : ℝ} (hB : 0 ≤ B) (hHB : ∀ a, ‖H a‖ ≤ B) :
    let b := ∫ z, wilsonEndpointRelativeProfile e' F z
    let R (z : Option (Option I) → T) := F z - b * wilsonFullHeatDiagonal τ z
    wilsonRelativeZeroMass τ (wilsonEndpointRelativeProfile e (endpointUpwardSource F H)) =
      wilsonRelativeZeroMass τ (wilsonEndpointRelativeProfile e (endpointUpwardSource R H)) := by
  intro b R
  have hD : Continuous (wilsonFullHeatDiagonal (I := Option (Option I)) (L := L) τ) := wilsonFullHeatDiagonal_continuous hτ
  have hR : Continuous R := hF.sub (continuous_const.mul hD)
  let c := wilsonDiagonalConnectorScalar τ H
  let A (z : I → T) := b * c * wilsonFullHeatDiagonal τ z
  have hS : endpointUpwardSource F H = fun z ↦ endpointUpwardSource R H z + A z := by
    funext z
    have hInt {f : (Option (Option I) → T) → ℂ} (hf : Continuous f) :
        Integrable (fun p : T × T ↦ H (p.1-p.2) * f (insertUpwardEndpoints z p.1 p.2)) μ₂ := by
      let g : C((Option (Option I) → T),ℂ) := ⟨f,hf⟩
      refine (integrable_const (B * ‖g‖)).mono' ?_ (.of_forall fun p ↦ ?_)
      · exact ((hH.comp (measurable_fst.sub measurable_snd)).mul (hf.measurable.comp
          (measurable_insertUpwardEndpoints.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
      · rw [norm_mul]
        exact mul_le_mul (hHB _) (g.norm_coe_le_norm _) (norm_nonneg _) hB
    have h : endpointUpwardSource R H z = endpointUpwardSource F H z - b * endpointUpwardSource (wilsonFullHeatDiagonal τ) H z := by
      unfold endpointUpwardSource
      rw [← integral_const_mul, ← integral_sub (hInt hF) ((hInt hD).const_mul b)]
      apply integral_congr_ae
      refine .of_forall fun q ↦ ?_
      dsimp [R]
      ring
    rw [h, wilsonFullHeatDiagonal_upward hτ H hH hB hHB]
    dsimp [A, c]
    ring
  have hC : Continuous (wilsonEndpointRelativeProfile e (endpointUpwardSource R H)) :=
    wilsonEndpointRelativeProfile_continuous e (endpointUpwardSource_continuous R H hR hH hB hHB)
  have hA : wilsonEndpointRelativeProfile e A = (fun z ↦ (b * c) * (compactDiagonalProfile4 L τ z : ℂ)) := by
    funext z
    change (b * c) * wilsonEndpointRelativeProfile e (wilsonFullHeatDiagonal τ) z = _
    rw [wilsonFullHeatDiagonal_relative_ofEquiv e τ]
  have hCA : Continuous (wilsonEndpointRelativeProfile e A) := by
    rw [hA]
    exact continuous_const.mul (Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous hτ))
  rw [hS]
  change wilsonRelativeZeroMass τ (fun z ↦ wilsonEndpointRelativeProfile e (endpointUpwardSource R H) z +
    wilsonEndpointRelativeProfile e A z) = _
  rw [wilsonRelativeZeroMass_add τ (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hCA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), hA, wilsonRelativeZeroMass_diagonal n hτ]
  simp

set_option maxHeartbeats 850000 in
theorem wilsonEndpointUpward_zeroMass_anchoredNorm_le (p N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type} [Fintype I] {n m : ℕ}, n ≤ N →
      ∀ {L r : ℝ} [Fact (0 < L)], 0 < r →
      ∀ (e : Fin (n + 1) ≃ I) (e' : Fin (m + 1) ≃ Option (Option I))
        (F : (Option (Option I) → PAMTorus L) → ℂ) (H : PAMTorus L → ℂ),
        Continuous F → (∀ a z, F (fun j ↦ a + z j) = F z) → Measurable H →
        ∀ (B : ℝ), 0 ≤ B → (∀ a, ‖H a‖ ≤ B) →
        let τ := δ * r ^ 2
        endpointAnchoredNorm r p (wilsonRelativeLift (wilsonRelativeZeroMass τ
          (wilsonEndpointRelativeProfile e (endpointUpwardSource F H)))) ≤
          (ENNReal.ofReal C * ENNReal.ofReal B) * endpointAnchoredNorm r p
            (wilsonRelativeLift (wilsonRelativeZeroMass τ (wilsonEndpointRelativeProfile e' F))) := by
  obtain ⟨C,hC,hP⟩ := wilsonEndpointRelativeZeroMass_anchoredNorm_le p hδ N
  refine ⟨C,hC,?_⟩
  intro I _ n m hn L r _ hr e e' F H hF hFS hH B hB hHB τ
  let U := PAMTorus L
  have hτ : 0 < τ := mul_pos hδ (sq_pos_of_pos hr)
  let b := ∫ z, wilsonEndpointRelativeProfile e' F z
  let R (z : Option (Option I) → U) := F z - b * wilsonFullHeatDiagonal τ z
  have hR : Continuous R := hF.sub (continuous_const.mul (wilsonFullHeatDiagonal_continuous hτ))
  have hRS (a : U) (z : Option (Option I) → U) : R (fun j ↦ a + z j) = R z := by
    simp only [R, hFS, wilsonFullHeatDiagonal_stationary]
  rw [wilsonEndpointUpward_zeroMass_eq e e' hτ F H hF hH hB hHB]
  have hU := endpointUpwardSource_continuous R H hR hH hB hHB
  have hProj := hP (n := n) hn (L := L) (r := r) hr (J := I) e (endpointUpwardSource R H) hU
    (endpointUpwardSource_stationary R H hRS)
  have hUp := endpointAnchoredNorm_upward (e 0) hr p R H hR.measurable hH hRS (ENNReal.ofReal B)
    (fun z ↦ by rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hHB z))
  have hEq : endpointAnchoredNorm r p (wilsonRelativeLift (wilsonRelativeZeroMass τ (wilsonEndpointRelativeProfile e' F))) =
      endpointAnchoredNorm r p R := by
    rw [← wilsonEndpointRelativeProfile_zeroMass_eq e' τ F]
    change endpointAnchoredNorm r p (wilsonRelativeLift (wilsonEndpointRelativeProfile e' R)) = _
    rw [wilsonEndpointRelativeProfile_lift_eq e' hRS, endpointAnchoredNorm_reindex 0 e' r p R hR.measurable hRS]
  rw [hEq, mul_assoc]
  exact hProj.trans (mul_le_mul_left' hUp _)

end PAM4D
