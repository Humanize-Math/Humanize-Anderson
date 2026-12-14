import PAM4D.TaggedThirdDaughterFamilies
import PAM4D.TaggedThirdRawPlacementBounds
import PAM4D.TaggedActualThirdDefectSource

/-! Weighted degree sums of the actual C₃ singular principal profiles and their raw corrections. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local instance taggedThirdRawActualFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

set_option maxHeartbeats 4500000 in
theorem taggedThirdRawActual4_weighted_bounds (p : ℕ) {ρ γ δ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ 1/2)
    {A₁ A₂ A₃ : ℝ} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (h₃ : 0 ≤ A₃) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
      (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
      (m : Fin 3 → ℂ) (hm : ∀ i, 1 ≤ (m i).re) {Bmass : ℝ} (hmass : ∀ i, ‖m i‖ ≤ Bmass)
      {G Q : Fin 3 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε t h : ℝ} (hε : 0 < ε) (ht : t < wilsonShortEnd ε ρ) (hh : 0 ≤ h),
      let Y := wilsonLogArityCap (P := P) p (u := 1) (by simp) (by simp) m G Q M
        (ρ := ρ) (γ := γ) hε hδ A
      Y 1 t ≤ ENNReal.ofReal (A₁*h) → Y 2 t ≤ ENNReal.ofReal (A₂*h) → Y 3 t ≤ ENNReal.ofReal (A₃*h^2) →
      let r := wilsonLogRadius ε t
      let X (v : ℝ) := wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A v
      let S := wilsonRetainedSlotDegrees (Fin 3) M
      (∀ n ∈ S, ∀ j : TaggedThirdPhysicalPlacement4 (fun v => (n v:ℕ)),
        let b := taggedThirdDaughterMovingMass4 (P := P) X M n j t
        let d := taggedThirdDaughterMovingTangent4 (P := P) m G Q M (ρ := ρ) (γ := γ) hε hδ A n j t
        ‖d.1*b.2+b.1*d.2‖ ≤ C*h^3) ∧
      (∑ n ∈ S, aritySpatialScale r 3 * endpointAnchoredNorm r p
        (wilsonRelativeLift (taggedThirdPrincipalPhysical4 (P := P) X M ε δ n t))) ≤ ENNReal.ofReal (C*h^2) ∧
      (∑ n ∈ S, aritySpatialScale r 3 * endpointAnchoredNorm r p
        (wilsonRelativeLift (taggedThirdPhysicalDefectCorrection4 (P := P) X m G Q M
          (ρ := ρ) (γ := γ) hε hδ A n t))) ≤ ENNReal.ofReal (C*h^2*(h+min 2 (Bmass*r^2))) := by
  obtain ⟨C₀,hC₀,hDaughter⟩ := taggedThirdDaughterFamilies4_actual_caps (P := P) p hρ hρ₁ hγ hδ hSmall
  obtain ⟨C₁,hC₁,hCorrection⟩ := taggedThirdRawDegreeCorrection4_bound (V := Fin 3) p hδ
  obtain ⟨C₂,hC₂,hPrincipal⟩ := taggedThirdRawDegreeMass4_bound (V := Fin 3) p hδ
  let R := max A₂ (C₀*(A₃+2*A₁*A₂))
  have hR : 0 ≤ R := h₂.trans (le_max_left _ _)
  let C := 2*R^2+6*C₁*R^2+6*C₂*R^2
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom m hm Bmass hmass G Q hG hQ M
    ε t h hε ht hh Y hx₁ hx₂ hx₃ r X S
  have hr : 0 < r := wilsonLogRadius_pos hε t
  have hs : taggedHeatClock ε t = r^2 := by
    unfold r taggedHeatClock wilsonLogRadius
    rw [mul_pow,← Real.exp_nat_mul]
    rfl
  let τ := δ*r^2
  have hτ : 0 < τ := mul_pos hδ (sq_pos_of_pos hr)
  have hNorm (μ : Measure (Fin 5 → PAMTorus L)) (a : ℂ) :
      0 ≤ taggedThirdProfileNorm4 r p τ μ a := by
    rw [taggedThirdProfileNorm4_eq]
    exact mul_nonneg (mul_nonneg (by positivity) (taggedThirdRawMoment4_nonneg hr p τ μ)) (norm_nonneg _)
  let J (i : Fin 3) (f : Bool) := taggedThirdBinarySplit4 i f
  let J' (i : Fin 3) (f : Bool) := hierarchyRemaining i \ (J i f).1
  let hJ₁ (i : Fin 3) (f : Bool) : (J i f).1.card = 1 := Finset.card_singleton _
  let hJ₂ (i : Fin 3) (f : Bool) := taggedThird_binary22_complement_card4 i (J i f) (hJ₁ i f)
  let a (i : Fin 3) (f : Bool) := taggedThirdDaughterMassFamily4 (P := P) (X t) M false i (J i f).1 (hJ₁ i f)
  let b (i : Fin 3) (f : Bool) := taggedThirdDaughterMassFamily4 (P := P) (X t) M true i (J' i f) (hJ₂ i f)
  let da (i : Fin 3) (f : Bool) (n : ↥(insert i (J i f).1) → Fin (M+1)) :=
    taggedThirdDaughterTangentFamily4 (P := P) m G Q M (ρ := ρ) (γ := γ) hε hδ A i (J i f).1
      (wilsonBlock_not_root i (J i f)) (hJ₁ i f) n t
  let db (i : Fin 3) (f : Bool) (n : ↥(insert i (J' i f)) → Fin (M+1)) :=
    taggedThirdDaughterTangentFamily4 (P := P) m G Q M (ρ := ρ) (γ := γ) hε hδ A i (J' i f)
      (wilsonComplement_not_root i (J i f).1) (hJ₂ i f) n t
  let e (i : Fin 3) (f : Bool) := taggedBinaryDegreePair M i (J i f).1
  let U (i : Fin 3) (f : Bool) (w : TaggedBinaryDegreeIndex M i) := a i f (e i f w).1*b i f (e i f w).2
  let D (i : Fin 3) (f : Bool) (w : TaggedBinaryDegreeIndex M i) :=
    da i f (e i f w).1*b i f (e i f w).2+a i f (e i f w).1*db i f (e i f w).2
  let z (i : Fin 3) := Complex.exp (-(m i)*(r^2:ℝ))-1
  have hCap (i : Fin 3) (f : Bool) :
      (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i (J i f).1)) M, ‖a i f n‖) ≤ R*h ∧
      (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i (J' i f))) M, ‖b i f n‖) ≤ R*h ∧
      (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i (J i f).1)) M, ‖da i f n‖) ≤ R*h^2 ∧
      (∑ n ∈ wilsonRetainedSlotDegrees (↥(insert i (J' i f))) M, ‖db i f n‖) ≤ R*h^2 := by
    have hL' := hDaughter hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom m hm hG hQ M hε ht i (J i f).1
      (wilsonBlock_not_root i (J i f)) (hJ₁ i f) (by positivity) (by positivity) (by positivity) hx₁ hx₂ hx₃
    have hR' := hDaughter hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom m hm hG hQ M hε ht i (J' i f)
      (wilsonComplement_not_root i (J i f).1) (hJ₂ i f) (by positivity) (by positivity) (by positivity) hx₁ hx₂ hx₃
    have hM : A₂*h ≤ R*h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh
    have hD : C₀*(A₃*h^2+2*(A₁*h)*(A₂*h)) ≤ R*h^2 := by
      calc
        _ = (C₀*(A₃+2*A₁*A₂))*h^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h)
    exact ⟨(hL'.1 false).trans hM,(hR'.1 true).trans hM,hL'.2.trans hD,hR'.2.trans hD⟩
  have hR₂ : 2*R^2 ≤ C := by unfold C; linarith [show 0 ≤ 6*C₁*R^2 by positivity,show 0 ≤ 6*C₂*R^2 by positivity]
  have hP₀ : 6*C₂*R^2 ≤ C := by unfold C; linarith [show 0 ≤ 2*R^2 by positivity,show 0 ≤ 6*C₁*R^2 by positivity]
  have hK₀ : 6*C₁*R^2 ≤ C := by unfold C; linarith [show 0 ≤ 2*R^2 by positivity,show 0 ≤ 6*C₂*R^2 by positivity]
  refine ⟨?_,?_,?_⟩
  · intro n hn j b₀ d₀
    let i := j.1
    let f := j.2.1
    let w : TaggedBinaryDegreeIndex M i := ⟨n,j.2.2⟩
    have hn' : wilsonSlotTotalDegree M n ≤ M := (Finset.mem_filter.mp hn).2
    have htot := wilsonBinaryDegree_total M i (J i f).1 w
    have hmem₁ : (e i f w).1 ∈ wilsonRetainedSlotDegrees (↥(insert i (J i f).1)) M := by
      simp only [wilsonRetainedSlotDegrees,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (Nat.le_add_right _ _).trans (htot.trans_le hn')
    have hmem₂ : (e i f w).2 ∈ wilsonRetainedSlotDegrees (↥(insert i (J' i f))) M := by
      simp only [wilsonRetainedSlotDegrees,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (Nat.le_add_left _ _).trans (htot.trans_le hn')
    have hS₁ {V : Type} (S : Finset V) (F : V → ℂ) {u : V} {x : ℝ} (hu : u ∈ S)
        (hF : (∑ n ∈ S, ‖F n‖) ≤ x) : ‖F u‖ ≤ x :=
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) hu).trans hF
    obtain ⟨ha,hb,hda,hdb⟩ := hCap i f
    change ‖D i f w‖ ≤ _
    unfold D
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hS₁ _ _ hmem₁ hda) (hS₁ _ _ hmem₂ hb) (norm_nonneg _) (by positivity))
      (mul_le_mul (hS₁ _ _ hmem₁ ha) (hS₁ _ _ hmem₂ hdb) (norm_nonneg _) (by positivity))).trans ?_
    calc
      _ = (2*R^2)*h^3 := by ring
      _ ≤ C*h^3 := mul_le_mul_of_nonneg_right hR₂ (by positivity)
  · let μ (i : Fin 3) (f : Bool) := taggedFreeThirdRaw4 (L := L) (r^2) i f
    let F (i : Fin 3) (f : Bool) (w : TaggedBinaryDegreeIndex M i) (x : Fin 5 → PAMTorus L) :=
      U i f w*compactRelativeMeasureSmoothing4 L τ (μ i f) (fun _ => 1) x
    have hF (i : Fin 3) (f : Bool) (w : TaggedBinaryDegreeIndex M i) : Continuous (F i f w) := by
      letI : IsFiniteMeasure (μ i f) := taggedFreeThirdRaw4_isFiniteMeasure (r^2) i f
      exact continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant hτ (μ i f))
    have hP (i : Fin 3) (f : Bool) :
        (∑ w ∈ wilsonRetainedSplitDegrees M i, aritySpatialScale r 3 * endpointAnchoredNorm r p
          (wilsonRelativeLift (F i f w))) ≤ ENNReal.ofReal (C₂*R^2*h^2) := by
      letI : IsFiniteMeasure (μ i f) := taggedFreeThirdRaw4_isFiniteMeasure (r^2) i f
      simp_rw [show ∀ w, aritySpatialScale r 3 * endpointAnchoredNorm r p (wilsonRelativeLift (F i f w)) =
        ENNReal.ofReal (taggedThirdProfileNorm4 r p τ (μ i f) (U i f w)) from
          fun w => taggedThirdProfileNorm4_eq_anchored hr hτ p (μ i f) (U i f w)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hNorm _ _)]
      exact ENNReal.ofReal_le_ofReal (hPrincipal hr hh hR i f M i (J i f).1 (a i f) (b i f)
        (hCap i f).1 (hCap i f).2.1)
    have hEq (n : Fin 3 → Fin (M+1)) : taggedThirdPrincipalPhysical4 (P := P) X M ε δ n t =
        fun x => ∑ j : TaggedThirdPhysicalPlacement4 (fun v => (n v:ℕ)), F j.1 j.2.1 ⟨n,j.2.2⟩ x := by
      unfold taggedThirdPrincipalPhysical4
      simp only [hs] <;> rfl
    simp only [hEq]
    refine (taggedThirdPhysicalPlacement_norm_sum_le M p r F (fun i f w => (hF i f w).measurable)).trans ?_
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun f _ => hP i f))).trans ?_
    simp only [Finset.sum_const,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Finset.card_univ,Nat.cast_ofNat]
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_ofNat (n := 3),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    exact ENNReal.ofReal_le_ofReal (by calc
      _ = (6*C₂*R^2)*h^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hP₀ (sq_nonneg h))
  · unfold taggedThirdPhysicalDefectCorrection4
    simp only [hs]
    refine (taggedThirdPhysicalPlacement_correction_sum_le hδ hr M p D (fun i f w => z i*U i f w)).trans ?_
    have hn (i : Fin 3) (f : Bool) :
        (∑ w ∈ wilsonRetainedSplitDegrees M i,
           ENNReal.ofReal (taggedThirdProfileNorm4 r p τ (taggedFreeThirdRaw4 (L := L) (r^2) i f) (D i f w) +
             taggedThirdProfileNorm4 r p τ (taggedFreeThirdRawDerivative4 (L := L) (r^2) i f) (z i*U i f w))) ≤
          ENNReal.ofReal (C₁*R^2*h^2*(h+min 2 (Bmass*r^2))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => add_nonneg (hNorm _ _) (hNorm _ _))]
      exact ENNReal.ofReal_le_ofReal (hCorrection hr hh hR (m i) ((by norm_num : (0:ℝ) ≤ 1).trans (hm i))
        (hmass i) i f M i (J i f).1 (a i f) (da i f) (b i f) (db i f)
        (hCap i f).1 (hCap i f).2.1 (hCap i f).2.2.1 (hCap i f).2.2.2)
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun f _ => hn i f))).trans ?_
    simp only [Finset.sum_const,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Finset.card_univ,Nat.cast_ofNat]
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_ofNat (n := 3),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    have hBm : 0 ≤ Bmass := (norm_nonneg _).trans (hmass 0)
    exact ENNReal.ofReal_le_ofReal (by calc
      _ = (6*C₁*R^2)*h^2*(h+min 2 (Bmass*r^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₀ (sq_nonneg h)) (by positivity))

end PAM4D
