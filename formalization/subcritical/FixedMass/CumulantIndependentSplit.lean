import PAM4D.MomentEnvelope
import PAM4D.RootedCumulantSplitting
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Mixed cumulants vanish across a nontrivial independent split. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Finset
open scoped BigOperators ENNReal Classical

namespace FixedMass
noncomputable section

private def leftSupported {V R : Type*} [DecidableEq V] [Zero R]
    (L : Finset V) (f : Finset V → R) (S : Finset V) : R :=
  if S ⊆ L then f S else 0

private def rightSupported {V R : Type*} [DecidableEq V] [Zero R]
    (L : Finset V) (f : Finset V → R) (S : Finset V) : R :=
  if Disjoint S L then f S else 0

private theorem subsetConvolution_supported_split {V R : Type*} [DecidableEq V] [CommRing R]
    (L : Finset V) (f g : Finset V → R) (S : Finset V) :
    subsetConvolution (leftSupported L f) (rightSupported L g) S = f (S ∩ L) * g (S \ L) := by
  classical
  have hD : S \ (S ∩ L) = S \ L := by
    ext i
    simp only [mem_sdiff, mem_inter]
    tauto
  have hDis : Disjoint (S \ L) L := disjoint_left.mpr fun _ h hL ↦ (mem_sdiff.mp h).2 hL
  rw [subsetConvolution, Finset.sum_eq_single (S ∩ L)]
  · simp [leftSupported, rightSupported, inter_subset_right, hD, hDis]
  · intro T hT hn
    have hTS := mem_powerset.mp hT
    by_cases hTL : T ⊆ L
    · have hD' : ¬ Disjoint (S \ T) L := by
        intro he
        apply hn
        refine Subset.antisymm (subset_inter hTS hTL) ?_
        intro i hi
        obtain ⟨hiS, hiL⟩ := mem_inter.mp hi
        by_contra hiT
        exact disjoint_left.mp he (mem_sdiff.mpr ⟨hiS, hiT⟩) hiL
      simp [rightSupported, hD']
    · simp [leftSupported, hTL]
  · exact fun h ↦ False.elim (h (mem_powerset.mpr inter_subset_left))

private theorem subsetConvolution_supported_left {V R : Type*} [DecidableEq V] [CommRing R]
    (L : Finset V) (f g : Finset V → R) :
    subsetConvolution (leftSupported L f) (leftSupported L g) =
      leftSupported L (subsetConvolution f g) := by
  classical
  funext S
  by_cases hSL : S ⊆ L
  · simp only [leftSupported, hSL, if_true, subsetConvolution]
    apply Finset.sum_congr rfl
    intro T hT
    simp [(mem_powerset.mp hT).trans hSL, (Finset.sdiff_subset : S \ T ⊆ S).trans hSL]
  · rw [leftSupported, if_neg hSL, subsetConvolution]
    apply Finset.sum_eq_zero
    intro T _
    by_cases hTL : T ⊆ L
    · have hd : ¬ S \ T ⊆ L := by
        intro hd
        apply hSL
        intro i hi
        by_cases hit : i ∈ T
        · exact hTL hit
        · exact hd (mem_sdiff.mpr ⟨hi, hit⟩)
      simp [leftSupported, hd]
    · simp [leftSupported, hTL]

/-- Rooted moment factorization forces every rooted cumulant that uses
an index in the independent complementary group to vanish. -/
theorem oneRootCumulant_eq_zero_of_moment_split
    {V R K : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CommRing K] [Algebra K R]
    (E : R →ₗ[K] K) (hE : E 1 = 1) (x : R) (Z : V → R) (L S : Finset V)
    (hm : ∀ T : Finset V, E (∏ i ∈ T, Z i) = E (∏ i ∈ T ∩ L, Z i) * E (∏ i ∈ T \ L, Z i))
    (hx : ∀ T : Finset V, E (x * ∏ i ∈ T, Z i) =
      E (x * ∏ i ∈ T ∩ L, Z i) * E (∏ i ∈ T \ L, Z i))
    (hS : ¬ S ⊆ L) : oneRootCumulant E x Z S = 0 := by
  classical
  let m (T : Finset V) := E (∏ i ∈ T, Z i)
  let r (T : Finset V) := E (x * ∏ i ∈ T, Z i)
  let c := oneRootCumulant E x Z
  have hExp : r = subsetConvolution c m := finiteMomentCumulant_oneRoot_block_expansion E hE x Z
  have hM : m = subsetConvolution (leftSupported L m) (rightSupported L m) :=
    funext fun T ↦ (hm T).trans (subsetConvolution_supported_split L m m T).symm
  have hR : r = subsetConvolution (leftSupported L r) (rightSupported L m) :=
    funext fun T ↦ (hx T).trans (subsetConvolution_supported_split L r m T).symm
  have hC : c = leftSupported L c := by
    apply subsetConvolution_cancel_right (m := m) (by simp [m, hE])
    calc
      subsetConvolution c m = r := hExp.symm
      _ = subsetConvolution (leftSupported L r) (rightSupported L m) := hR
      _ = subsetConvolution (subsetConvolution (leftSupported L c) (leftSupported L m))
          (rightSupported L m) := by rw [subsetConvolution_supported_left, ← hExp]
      _ = subsetConvolution (leftSupported L c) m := by rw [subsetConvolution_assoc, ← hM]
  exact (congrFun hC S).trans (if_neg hS)

private theorem integral_complex_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y P) :
    (∫ ω, X ω * Y ω ∂P) = (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P := by
  have hPair := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hInd
  letI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map hX.aemeasurable
  letI : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map hY.aemeasurable
  have hM : Continuous (fun z : ℂ × ℂ ↦ z.1 * z.2) := continuous_fst.mul continuous_snd
  have hProd := integral_prod_mul (μ := P.map X) (ν := P.map Y) (id : ℂ → ℂ) id
  simp only [id_eq] at hProd
  have hIX : (∫ z, z ∂P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX.aemeasurable (continuous_id : Continuous (id : ℂ → ℂ)).aestronglyMeasurable
  have hIY : (∫ z, z ∂P.map Y) = ∫ ω, Y ω ∂P :=
    integral_map hY.aemeasurable (continuous_id : Continuous (id : ℂ → ℂ)).aestronglyMeasurable
  rw [← integral_map (hX.prodMk hY).aemeasurable hM.aestronglyMeasurable, hPair, hProd, hIX, hIY]

private theorem integral_product_split_of_indepFun
    {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : V → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (L T : Finset V)
    (hInd : IndepFun (fun ω (i : L) ↦ X i.1 ω) (fun ω (i : {i // i ∉ L}) ↦ X i.1 ω) P)
    (f : (L → ℂ) → ℂ) (hf : Measurable f) :
    (∫ ω, f (fun i ↦ X i.1 ω) * ∏ i ∈ T, X i ω ∂P) =
      (∫ ω, f (fun i ↦ X i.1 ω) * ∏ i ∈ T ∩ L, X i ω ∂P) *
        ∫ ω, ∏ i ∈ T \ L, X i ω ∂P := by
  let XL (ω : Ω) (i : L) := X i.1 ω
  let XR (ω : Ω) (i : {i // i ∉ L}) := X i.1 ω
  let A (a : L → ℂ) := f a * ∏ i ∈ T, if h : i ∈ L then a ⟨i, h⟩ else 1
  let B (b : {i // i ∉ L} → ℂ) := ∏ i ∈ T, if h : i ∉ L then b ⟨i, h⟩ else 1
  have hA : Measurable A := hf.mul (Finset.measurable_prod _ fun i _ ↦ by
    by_cases h : i ∈ L
    · simpa only [dif_pos h] using measurable_pi_apply (⟨i, h⟩ : L)
    · simp only [dif_neg h]; exact measurable_const)
  have hB : Measurable B := Finset.measurable_prod _ fun i _ ↦ by
    by_cases h : i ∉ L
    · simpa only [dif_pos h] using measurable_pi_apply (⟨i, h⟩ : {i // i ∉ L})
    · simp only [dif_neg h]; exact measurable_const
  have hXL : Measurable XL := measurable_pi_lambda _ fun i ↦ hX i.1
  have hXR : Measurable XR := measurable_pi_lambda _ fun i ↦ hX i.1
  have hAp (ω : Ω) : A (XL ω) = f (XL ω) * ∏ i ∈ T ∩ L, X i ω := by
    apply congrArg (f (XL ω) * ·)
    change (∏ i ∈ T, if h : i ∈ L then XL ω ⟨i, h⟩ else 1) = _
    refine (Finset.prod_subset inter_subset_left fun i hi hiTL ↦ dif_neg (fun hiL ↦
      hiTL (mem_inter.mpr ⟨hi, hiL⟩))).symm.trans ?_
    exact Finset.prod_congr rfl fun i hi ↦ dif_pos (mem_inter.mp hi).2
  have hBp (ω : Ω) : B (XR ω) = ∏ i ∈ T \ L, X i ω := by
    change (∏ i ∈ T, if h : i ∉ L then XR ω ⟨i, h⟩ else 1) = _
    refine (Finset.prod_subset sdiff_subset fun i hi hiTL ↦ dif_neg (fun hiL ↦
      hiTL (mem_sdiff.mpr ⟨hi, hiL⟩))).symm.trans ?_
    exact Finset.prod_congr rfl fun i hi ↦ dif_pos (mem_sdiff.mp hi).2
  have h := integral_complex_mul_of_indepFun (hA.comp hXL) (hB.comp hXR) (hInd.comp hA hB)
  change (∫ ω, A (XL ω) * B (XR ω) ∂P) = (∫ ω, A (XL ω) ∂P) * ∫ ω, B (XR ω) ∂P at h
  simp_rw [hAp, hBp, mul_assoc, Finset.prod_inter_mul_prod_diff] at h
  exact h

/-- The literal stochastic cumulant vanishes whenever its measurable
arguments split into two nonempty independent families. -/
theorem uvOrderedCumulant_eq_zero_of_indepFun_split
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : V → Ω → ℂ) (hX : ∀ i, Measurable (X i))
    (hMom : ∀ i (n : ℕ), MemLp (X i) n P) (L : Finset V)
    (hL : L.Nonempty) (hR : ∃ j, j ∉ L)
    (hInd : IndepFun (fun ω (i : L) ↦ X i.1 ω) (fun ω (i : {i // i ∉ L}) ↦ X i.1 ω) P) :
    uvOrderedCumulant P X = 0 := by
  classical
  let M (ω : Ω) := 1 + ∑ i, ‖X i ω‖
  have hM (ω : Ω) : 1 ≤ M ω := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hPM (n : ℕ) : Integrable (fun ω ↦ M ω ^ n) P := by
    have hLp : MemLp M n P := (memLp_const 1).add
      (memLp_finset_sum Finset.univ fun i _ ↦ (hMom i n).norm)
    exact (hLp.integrable_norm_pow' (p := n)).congr (ae_of_all _ fun ω ↦ by
      change ‖M ω‖ ^ n = M ω ^ n
      rw [Real.norm_of_nonneg (zero_le_one.trans (hM ω))])
  let R := momentEnvelopeAlgebra M hM
  let E : R →ₗ[ℂ] ℂ := momentEnvelopeExpectation hPM
  let Z (i : V) : R := ⟨X i, hX i, 1, zero_le_one, 1, fun ω ↦ by
    simp only [one_mul, pow_one, M]
    exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (X j ω)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)⟩
  have hE : E 1 = 1 := momentEnvelopeExpectation_one hPM
  have hZ : finiteMomentCumulant E Z = uvOrderedCumulant P X := momentEnvelopeExpectation_cumulant hPM Z
  obtain ⟨i, hi⟩ := hL
  obtain ⟨j, hj⟩ := hR
  have hRem : ¬ hierarchyRemaining i ⊆ L := by
    intro hh
    exact hj (hh (mem_erase.mpr ⟨fun h ↦ hj (h ▸ hi), mem_univ j⟩))
  have hXMom (T : Finset V) (a : R) : E (a * ∏ k ∈ T, Z k) = ∫ ω, a.1 ω * ∏ k ∈ T, X k ω ∂P := by
    change (∫ ω, (R.val (a * ∏ k ∈ T, Z k)) ω ∂P) = _
    simp only [map_mul, map_prod, Pi.mul_apply, Finset.prod_apply]
    rfl
  have hXMom₀ (T : Finset V) : E (∏ k ∈ T, Z k) = ∫ ω, ∏ k ∈ T, X k ω ∂P := by
    have h := hXMom T 1
    change E ((1 : R) * ∏ k ∈ T, Z k) = ∫ ω, (1 : ℂ) * ∏ k ∈ T, X k ω ∂P at h
    simpa only [one_mul] using h
  have hRoot : finiteMomentCumulant E Z = oneRootCumulant E (Z i) Z (hierarchyRemaining i) := by
    simpa only [Function.update_eq_self] using finiteCumulant_updated_eq_oneRoot E Z i (Z i)
  rw [← hZ, hRoot]
  refine oneRootCumulant_eq_zero_of_moment_split E hE (Z i) Z L (hierarchyRemaining i)
    (fun T ↦ ?_) (fun T ↦ ?_) hRem
  · have h := integral_product_split_of_indepFun X hX L T hInd (fun _ ↦ 1) measurable_const
    simpa only [hXMom₀, one_mul] using h
  · have h := integral_product_split_of_indepFun X hX L T hInd (fun a ↦ a ⟨i, hi⟩) (measurable_pi_apply _)
    rw [hXMom, hXMom, hXMom₀]
    exact h

private theorem lintegral_enorm_fintype_prod_le
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : I → Ω → ℂ)
    (hX : ∀ i, AEStronglyMeasurable (X i) P) {k : ℕ} (hCard : Fintype.card I ≤ k) :
    (∫⁻ ω, ‖∏ i, X i ω‖ₑ ∂P) ≤ ∏ i, eLpNorm (X i) k P := by
  let d := Fintype.card I
  let a : ℝ := d
  have hd : 0 < d := Fintype.card_pos
  have ha : 0 < a := by dsimp only [a]; exact_mod_cast hd
  have hSum : (∑ _ : I, a⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_inv_cancel₀ ha.ne'
  have hPow (z : ℝ≥0∞) : (z ^ a) ^ a⁻¹ = z := by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ ha.ne', ENNReal.rpow_one]
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := P) (Finset.univ : Finset I)
    (f := fun i ω ↦ ‖X i ω‖ₑ ^ a) (fun i _ ↦ (hX i).enorm.pow_const a)
    (p := fun _ ↦ a⁻¹) hSum (fun _ _ ↦ inv_nonneg.mpr ha.le)
  simp_rw [hPow] at h
  have hLarge (i : I) : eLpNorm (X i) (d : ℝ≥0∞) P ≤ eLpNorm (X i) k P :=
    eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hCard) (hX i)
  have hd₀ : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hMoment (i : I) : (∫⁻ ω, ‖X i ω‖ₑ ^ a ∂P) ^ a⁻¹ = eLpNorm (X i) d P := by
    rw [eLpNorm_eq_lintegral_rpow_enorm hd₀ (by simp), ENNReal.toReal_natCast, one_div]
  have hEnorm (ω : Ω) : ‖∏ i, X i ω‖ₑ = ∏ i, ‖X i ω‖ₑ := by
    rw [← ofReal_norm_eq_enorm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    simp only [ofReal_norm_eq_enorm]
  simp_rw [hMoment] at h
  simp_rw [hEnorm]
  exact h.trans (Finset.prod_le_prod' fun i _ ↦ hLarge i)

theorem integrable_fintype_prod_of_memLp
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : I → Ω → ℂ)
    {k : ℕ} (hCard : Fintype.card I ≤ k)
    (hLp : ∀ i, MemLp (X i) k P) : Integrable (fun ω ↦ ∏ i, X i ω) P := by
  have hX (i : I) := (hLp i).aestronglyMeasurable
  refine ⟨(Finset.aestronglyMeasurable_prod _ fun i _ ↦ hX i),
    hasFiniteIntegral_iff_enorm.mpr ((lintegral_enorm_fintype_prod_le X hX hCard).trans_lt ?_)⟩
  exact ENNReal.prod_lt_top (fun i _ ↦ (hLp i).eLpNorm_lt_top)

noncomputable local instance cumulantIndependentSplitFintypeSetoid {V : Type*} [Fintype V] :
    Fintype (Setoid V) := diagramPartitionsFintype V
noncomputable local instance cumulantIndependentSplitFintypeQuotient {V : Type*} [Fintype V] (p : Setoid V) :
    Fintype (Quotient p) := Fintype.ofFinite _

private theorem uvDependentBlock_nonempty {V : Type*} (p : Setoid V) (b : Quotient p) :
    Nonempty (UVDependentBlock p b) := ⟨⟨b.out, Quotient.out_eq b⟩⟩

/-- Sum of the absolute partition coefficients for the given arity. -/
def cumulantWeightSum (V : Type*) [Fintype V] : ℝ :=
  ∑ p : Setoid V, ‖(diagramPartitionWeight p : ℂ)‖

theorem cumulantWeightSum_nonneg (V : Type*) [Fintype V] : 0 ≤ cumulantWeightSum V :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- A cumulant is bounded by the product of the Lᵏ norms of its slots,
times the absolute partition coefficients. -/
theorem norm_uvOrderedCumulant_le_of_slotLpBounds
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : V → Ω → ℂ) (hX : ∀ i, Measurable (X i))
    (B : V → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hLp : ∀ i, eLpNorm (X i) (Fintype.card V) P ≤ ENNReal.ofReal (B i)) :
    ‖uvOrderedCumulant P X‖ ≤ cumulantWeightSum V * ∏ i, B i := by
  have hBlock (p : Setoid V) (b : Quotient p) :
      ‖∫ ω, ∏ i : UVDependentBlock p b, X i.1 ω ∂P‖ ≤ ∏ i : UVDependentBlock p b, B i.1 := by
    letI := uvDependentBlock_nonempty p b
    apply (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ ↦ hB i.1)).mp
    rw [ofReal_norm_eq_enorm, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hB i.1)]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_enorm_fintype_prod_le
      (fun i : UVDependentBlock p b ↦ X i.1) (fun i ↦ (hX i.1).aestronglyMeasurable)
      (k := Fintype.card V) (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans ?_)
    exact Finset.prod_le_prod' fun i _ ↦ hLp i.1
  have hProd (p : Setoid V) : (∏ b : Quotient p, ∏ i : UVDependentBlock p b, B i.1) = ∏ i, B i :=
    (Fintype.prod_sigma (fun j : Sigma (UVDependentBlock p) ↦ B j.2.1)).symm.trans
      ((Equiv.sigmaFiberEquiv (Quotient.mk p)).prod_comp B)
  unfold uvOrderedCumulant cumulantWeightSum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [norm_mul, norm_prod, ← hProd p]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun b _ ↦ hBlock p b))
    (norm_nonneg _)

/-- Changing the slots by at most `δ` in Lᵏ changes their cumulant by a
constant depending on the arity times `δ B^(k-1)`. -/
theorem norm_uvOrderedCumulant_sub_le_of_slotLpError
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    (X Y : V → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    {B δ : ℝ} (hδ : 0 ≤ δ) (hδB : δ ≤ B)
    (hBound : ∀ i, eLpNorm (Y i) (Fintype.card V) P ≤ ENNReal.ofReal B)
    (hError : ∀ i, eLpNorm (X i - Y i) (Fintype.card V) P ≤ ENNReal.ofReal δ) :
    ‖uvOrderedCumulant P X - uvOrderedCumulant P Y‖ ≤
      (Fintype.card (V → Bool) : ℝ) * (cumulantWeightSum V * (δ * B ^ (Fintype.card V - 1))) := by
  let Z (i : V) (b : Bool) : Ω → ℂ := if b then Y i else X i - Y i
  let A (b : Bool) := if b then B else δ
  let k := Fintype.card V
  have hB : 0 ≤ B := hδ.trans hδB
  have hM (i : V) (b : Bool) : Measurable (Z i b) := by
    cases b
    · exact (hX i).sub (hY i)
    · exact hY i
  have hLp (i : V) (b : Bool) : eLpNorm (Z i b) k P ≤ ENNReal.ofReal (A b) := by
    cases b
    · exact hError i
    · exact hBound i
  have hLpMem (i : V) (b : Bool) : MemLp (Z i b) k P :=
    ⟨(hM i b).aestronglyMeasurable, (hLp i b).trans_lt ENNReal.ofReal_lt_top⟩
  have hI (a : V → Bool) (p : Setoid V) (b : Quotient p) :
      Integrable (fun ω ↦ ∏ i : UVDependentBlock p b, Z i.1 (a i.1) ω) P := by
    letI := uvDependentBlock_nonempty p b
    exact integrable_fintype_prod_of_memLp (fun i : UVDependentBlock p b ↦ Z i.1 (a i.1))
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
      (fun i ↦ hLpMem i.1 (a i.1))
  have hSum : (fun i ω ↦ ∑ b : Bool, Z i b ω) = X := by
    funext i ω
    rw [Fintype.sum_bool]
    change Y i ω + (X i ω - Y i ω) = X i ω
    abel
  let C (a : V → Bool) := uvOrderedCumulant P (fun i ↦ Z i (a i))
  let a₀ : V → Bool := fun _ ↦ true
  have hC : uvOrderedCumulant P X = ∑ a : V → Bool, C a := by
    rw [← hSum, uvOrderedCumulant_sum_choices Z hI]
  have hC₀ : C a₀ = uvOrderedCumulant P Y := rfl
  let s := (Finset.univ : Finset (V → Bool)).erase a₀
  have hDiff : uvOrderedCumulant P X - uvOrderedCumulant P Y = ∑ a ∈ s, C a := by
    rw [hC, ← Finset.sum_erase_add _ _ (Finset.mem_univ a₀), hC₀, add_sub_cancel_right]
  have hA (b : Bool) : 0 ≤ A b ∧ A b ≤ B := by
    cases b
    · exact ⟨hδ, hδB⟩
    · exact ⟨hB, le_rfl⟩
  have hTerm (a : V → Bool) (ha : a ∈ s) : ‖C a‖ ≤ cumulantWeightSum V * (δ * B ^ (k - 1)) := by
    have hNe : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    have hOne : ∃ i, a i = false := Classical.byContradiction fun hn ↦ by
      apply hNe
      funext i
      cases hb : a i with
      | false => exact (hn ⟨i, hb⟩).elim
      | true => rfl
    obtain ⟨i, hi⟩ := hOne
    have hProd : (∏ j, A (a j)) ≤ δ * B ^ (k - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ A (a j)) (Finset.mem_univ i), hi]
      change δ * (∏ j ∈ (Finset.univ : Finset V).erase i, A (a j)) ≤ _
      apply mul_le_mul_of_nonneg_left _ hδ
      refine (Finset.prod_le_prod (fun j _ ↦ (hA (a j)).1) (fun j _ ↦ (hA (a j)).2)).trans_eq ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    exact (norm_uvOrderedCumulant_le_of_slotLpBounds (fun i ↦ Z i (a i)) (fun i ↦ hM i (a i))
      (fun i ↦ A (a i)) (fun i ↦ (hA (a i)).1) (fun i ↦ hLp i (a i))).trans
      (mul_le_mul_of_nonneg_left hProd (cumulantWeightSum_nonneg V))
  rw [hDiff]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hTerm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s)
    (mul_nonneg (cumulantWeightSum_nonneg V) (mul_nonneg hδ (pow_nonneg hB _)))

/-- Quantitative cumulant clustering from an independent approximation
to the slots in the two groups. -/
theorem norm_uvOrderedCumulant_le_of_indepFun_approximation
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    (X Y : V → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hMom : ∀ i (n : ℕ), MemLp (Y i) n P) (L : Finset V)
    (hL : L.Nonempty) (hR : ∃ j, j ∉ L)
    (hInd : IndepFun (fun ω (i : L) ↦ Y i.1 ω) (fun ω (i : {i // i ∉ L}) ↦ Y i.1 ω) P)
    {B δ : ℝ} (hδ : 0 ≤ δ) (hδB : δ ≤ B)
    (hBound : ∀ i, eLpNorm (Y i) (Fintype.card V) P ≤ ENNReal.ofReal B)
    (hError : ∀ i, eLpNorm (X i - Y i) (Fintype.card V) P ≤ ENNReal.ofReal δ) :
    ‖uvOrderedCumulant P X‖ ≤
      (Fintype.card (V → Bool) : ℝ) * (cumulantWeightSum V * (δ * B ^ (Fintype.card V - 1))) := by
  have h := norm_uvOrderedCumulant_sub_le_of_slotLpError X Y hX hY hδ hδB hBound hError
  rwa [uvOrderedCumulant_eq_zero_of_indepFun_split Y hY hMom L hL hR hInd, sub_zero] at h

/-- A far pair of centres forces a gap in some consecutive distance
annuli. The annuli split the finite collection by a fixed separation. -/
theorem exists_finset_separated_split_of_far_pair
    {V T : Type*} [Fintype V] [PseudoMetricSpace T] (x : V → T) (a b : V)
    {r : ℝ} (hr : 0 < r) (hFar : ((Fintype.card V : ℝ) + 1) * r ≤ dist (x a) (x b)) :
    ∃ L : Finset V, a ∈ L ∧ b ∉ L ∧ ∀ i ∈ L, ∀ j ∉ L, r ≤ dist (x i) (x j) := by
  classical
  let k := Fintype.card V
  let A (n : ℕ) := Finset.univ.filter (fun i ↦ dist (x a) (x i) < ((n : ℝ) + 1) * r)
  have hA (n : ℕ) (i : V) : i ∈ A n ↔ dist (x a) (x i) < ((n : ℝ) + 1) * r := by
    simp [A]
  have hMon : Monotone A := by
    intro n m hnm i hi
    exact (hA m i).2 ((hA n i).1 hi |>.trans_le (mul_le_mul_of_nonneg_right
      (add_le_add_right (by exact_mod_cast hnm) 1) hr.le))
  have hIn (n : ℕ) : a ∈ A n := by
    apply (hA n a).2
    rw [dist_self]
    positivity
  have hOut {n : ℕ} (hn : n ≤ k) : b ∉ A n := by
    intro hb
    have h := (hA n b).1 hb
    have h' : ((n : ℝ) + 1) * r ≤ ((k : ℝ) + 1) * r :=
      mul_le_mul_of_nonneg_right (add_le_add_right (by exact_mod_cast hn) 1) hr.le
    exact not_lt_of_ge (h'.trans hFar) h
  have hPlateau : ∃ n < k, A n = A (n + 1) := Classical.byContradiction fun hNone ↦ by
    have hStrict {n : ℕ} (hn : n < k) : (A n).card < (A (n + 1)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hMon (Nat.le_succ n), fun he ↦ hNone ⟨n, hn, he⟩⟩)
    have hCard (n : ℕ) (hn : n ≤ k) : n + 1 ≤ (A n).card := by
      induction n with
      | zero => exact Finset.card_pos.mpr ⟨a, hIn 0⟩
      | succ n ih =>
        have hn' : n < k := lt_of_lt_of_le (Nat.lt_succ_self n) hn
        have hStep := hStrict hn'
        have hOld := ih hn'.le
        omega
    exact Nat.not_succ_le_self k ((hCard k le_rfl).trans (Finset.card_le_univ (A k)))
  obtain ⟨n, hn, hEq⟩ := hPlateau
  refine ⟨A n, hIn n, hOut hn.le, ?_⟩
  intro i hi j hj
  have hNear := (hA n i).1 hi
  have hFar' : ((n + 1 : ℕ) + 1 : ℝ) * r ≤ dist (x a) (x j) := by
    apply le_of_not_gt
    intro hj'
    apply hj
    rw [hEq]
    exact (hA (n + 1) j).2 hj'
  have hTri := dist_triangle (x a) (x i) (x j)
  push_cast at hFar'
  linarith only [hNear, hFar', hTri]

/-- A far pair of endpoints implies a long argument or a split with
separated centres for arguments whose own two endpoints stay close. -/
theorem long_argument_or_exists_separated_split_of_far_endpoints
    {V T : Type*} [Fintype V] [PseudoMetricSpace T] (x y : V → T)
    (a b : V) (u v : Bool) {r : ℝ} (hr : 0 < r)
    (hFar : (4 * ((Fintype.card V : ℝ) + 1) + 2) * r ≤
      dist (if u then x a else y a) (if v then x b else y b)) :
    (∃ i, r < dist (x i) (y i)) ∨
      ∃ L : Finset V, a ∈ L ∧ b ∉ L ∧ ∀ i ∈ L, ∀ j ∉ L, 4 * r ≤ dist (x i) (x j) := by
  classical
  by_cases h : ∃ i, r < dist (x i) (y i)
  · exact Or.inl h
  · have hNear (i : V) : dist (x i) (y i) ≤ r := le_of_not_gt fun hi ↦ h ⟨i, hi⟩
    let c := if u then x a else y a
    let d := if v then x b else y b
    have hAc : dist c (x a) ≤ r := by
      cases u
      · simpa only [c, Bool.false_eq_true, if_false, dist_comm (y a) (x a)] using hNear a
      · simp [c, hr.le]
    have hBd : dist (x b) d ≤ r := by
      cases v
      · exact hNear b
      · simp [d, hr.le]
    have hTri₁ := dist_triangle c (x a) d
    have hTri₂ := dist_triangle (x a) (x b) d
    have hFar' : ((Fintype.card V : ℝ) + 1) * (4 * r) ≤ dist (x a) (x b) := by
      change (4 * ((Fintype.card V : ℝ) + 1) + 2) * r ≤ dist c d at hFar
      linarith only [hFar, hTri₁, hTri₂, hAc, hBd]
    exact Or.inr (exists_finset_separated_split_of_far_pair x a b (by positivity) hFar')

end
end FixedMass
