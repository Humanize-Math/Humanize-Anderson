import PAM4D.WilsonPhysicalDuhamelSplit
import PAM4D.WilsonFiniteDuhamelSum

/-!
# Sum the exact physical connector terms in the complete norm
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : Type} [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (V × Bool → PAMTorus L)

abbrev WilsonDegreeSplit (n : V → ℕ) (i : V) := {ab // ab ∈ antidiagonal (n i)}
abbrev WilsonEndpointSplit (i : V) := {B // B ∈ (hierarchyRemaining i).powerset}

def wilsonCompleteUpwardTerm (X : V → ℕ → T → T → Ω → ℂ) (H : V → T → ℂ)
    (n : V → ℕ) (i : V) (j : WilsonDegreeSplit n i) : Z → ℂ :=
  endpointUpwardSource (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2) (H i)

def wilsonCompleteBinaryTerm (X : V → ℕ → T → T → Ω → ℂ) (H : V → T → ℂ)
    (n : V → ℕ) (i : V) (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) (z : Z) : ℂ :=
  endpointBinarySource (wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1)
    (wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1)) (H i)
    (z ∘ wilsonBinaryExteriorIndex i B.1 (mem_powerset.mp B.2))

def wilsonCompleteConnectorSum (X : V → ℕ → T → T → Ω → ℂ) (H : V → T → ℂ)
    (n : V → ℕ) (z : Z) : ℂ :=
  ∑ i, ∑ j : WilsonDegreeSplit n i,
    (wilsonCompleteUpwardTerm (P := P) X H n i j z + (∑ B : WilsonEndpointSplit i,
      wilsonCompleteBinaryTerm (P := P) X H n i j B z))

set_option maxHeartbeats 850000 in
theorem wilsonCompleteConnectorSum_norm_le {r : ℝ} (p k : ℕ)
    (X : V → ℕ → T → T → Ω → ℂ) (H : V → T → ℂ) (n : V → ℕ)
    (hH : ∀ i, Measurable (H i))
    (hUp : ∀ i (j : WilsonDegreeSplit n i), Measurable (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2))
    (hLeft : ∀ i (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i),
      Measurable (wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1))
    (hRight : ∀ i (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i),
      Measurable (wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1))) :
    aritySpatialScale r k * endpointAnchoredNorm r p (wilsonCompleteConnectorSum (P := P) X H n) ≤
      (∑ i, ∑ j : WilsonDegreeSplit n i,
        (aritySpatialScale r k * endpointAnchoredNorm r p (wilsonCompleteUpwardTerm (P := P) X H n i j) +
          (∑ B : WilsonEndpointSplit i,
            aritySpatialScale r k * endpointAnchoredNorm r p (wilsonCompleteBinaryTerm (P := P) X H n i j B)))) := by
  let U := wilsonCompleteUpwardTerm (P := P) X H n
  let Y := wilsonCompleteBinaryTerm (P := P) X H n
  have hUM (i : V) (j : WilsonDegreeSplit n i) : Measurable (U i j) :=
    endpointUpwardSource_measurable _ _ (hUp i j) (hH i)
  have hYM (i : V) (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) : Measurable (Y i j B) :=
    (endpointBinarySource_measurable _ _ _ (hLeft i j B) (hRight i j B) (hH i)).comp
      (measurable_pi_lambda _ fun s ↦ measurable_pi_apply (wilsonBinaryExteriorIndex i B.1 (mem_powerset.mp B.2) s))
  have hV (i : V) (j : WilsonDegreeSplit n i) : Measurable (fun z : Z ↦ U i j z + (∑ B, Y i j B z)) :=
    (hUM i j).add (Finset.measurable_sum _ fun B _ ↦ hYM i j B)
  unfold wilsonCompleteConnectorSum
  simp_rw [← Finset.mul_sum, ← mul_add]
  simp_rw [← Finset.mul_sum]
  apply mul_le_mul_left'
  refine (endpointAnchoredNorm_finset_sum_le r p univ _
    (fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hV i j)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  refine (endpointAnchoredNorm_finset_sum_le r p univ _ (fun j _ ↦ hV i j)).trans ?_
  apply Finset.sum_le_sum
  intro j _
  exact (endpointAnchoredNorm_add_le r p (hUM i j)).trans (add_le_add_left
    (endpointAnchoredNorm_finset_sum_le r p univ _ fun B _ ↦ hYM i j B) _)

set_option maxHeartbeats 850000 in
theorem wilsonCompleteConnectorSum_eq_integral
    (X : V → ℕ → T → T → Ω → ℂ) (H : V → T → ℂ) (n : V → ℕ)
    (hH : ∀ i, Measurable (H i)) (hHB : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖H i z‖ ≤ K)
    (hUp : ∀ i (j : WilsonDegreeSplit n i), Continuous (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2))
    (hLeft : ∀ i (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i),
      Continuous (wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1))
    (hRight : ∀ i (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i),
      Continuous (wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1))) (x : Z) :
    wilsonCompleteConnectorSum (P := P) X H n x =
      ∑ i, ∫ z : T × T, ∑ j : WilsonDegreeSplit n i,
        H i (z.1 - z.2) *
          (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2 (insertUpwardEndpoints x z.1 z.2) +
            ∑ B ∈ (hierarchyRemaining i).powerset.attach,
              wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1
                (unoptionEndpoints (x ∘ wilsonBinaryExteriorIndex i B.1 (mem_powerset.mp B.2) ∘ Sum.inl, z.1)) *
              wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1)
                (unoptionEndpoints (x ∘ wilsonBinaryExteriorIndex i B.1 (mem_powerset.mp B.2) ∘ Sum.inr, z.2)))
          ∂(volume.prod volume) := by
  let μ : Measure (T × T) := (volume : Measure T).prod volume
  unfold wilsonCompleteConnectorSum
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨K, hK, hKi⟩ := hHB i
  let h (z : T × T) := H i (z.1 - z.2)
  have hHM : Measurable h := (hH i).comp (measurable_fst.sub measurable_snd)
  have hInt (f : (T × T) → ℂ) (hf : Continuous f) : Integrable (fun z ↦ h z * f z) μ := by
    let F : C(T × T, ℂ) := ⟨f, hf⟩
    refine (integrable_const (K * ‖F‖)).mono' (hHM.mul hf.measurable).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hKi _) (F.norm_coe_le_norm z) (norm_nonneg _) hK
  let U (j : WilsonDegreeSplit n i) (z : T × T) :=
    wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2 (insertUpwardEndpoints x z.1 z.2)
  let Y (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) (z : T × T) :=
    wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1
      (unoptionEndpoints (x ∘ wilsonBinaryExteriorIndex i B.1 (mem_powerset.mp B.2) ∘ Sum.inl, z.1)) *
    wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1)
      (unoptionEndpoints (x ∘ wilsonBinaryExteriorIndex i B.1 (mem_powerset.mp B.2) ∘ Sum.inr, z.2))
  have hU (j : WilsonDegreeSplit n i) : Continuous (U j) := by
    apply (hUp i j).comp
    exact continuous_unoptionEndpoints.comp
      ((continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  have hY (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) : Continuous (Y j B) := by
    exact ((hLeft i j B).comp (continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_fst))).mul
      ((hRight i j B).comp (continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_snd)))
  have hY₀ (j : WilsonDegreeSplit n i) : Continuous (fun z ↦ ∑ B ∈ (hierarchyRemaining i).powerset.attach, Y j B z) :=
    continuous_finset_sum _ (fun B _ ↦ hY j B)
  change (∑ j, (wilsonCompleteUpwardTerm (P := P) X H n i j x + (∑ B, wilsonCompleteBinaryTerm (P := P) X H n i j B x))) =
    ∫ z, ∑ j : WilsonDegreeSplit n i, h z * (U j z + ∑ B ∈ (hierarchyRemaining i).powerset.attach, Y j B z) ∂μ
  rw [integral_finset_sum _ (fun j _ ↦ hInt _ ((hU j).add (hY₀ j)))]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_add, Finset.mul_sum]
  rw [integral_add (hInt _ (hU j))]
  · rw [integral_finset_sum _ (fun B _ ↦ hInt _ (hY j B))]
    congr 1
    change (∑ B ∈ (hierarchyRemaining i).powerset.attach, wilsonCompleteBinaryTerm (P := P) X H n i j B x) = _
    apply Finset.sum_congr rfl
    intro B _
    unfold wilsonCompleteBinaryTerm endpointBinarySource
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp [h, Y]; ac_rfl)
  · simpa only [Finset.mul_sum] using hInt _ (hY₀ j)

end PAM4D
