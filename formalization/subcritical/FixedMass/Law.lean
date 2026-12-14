import FixedMass.Flow
import PAM4D.GaussianMoment
import PAM4D.NumericalGaussianCharacteristic
import PAM4D.NoiseLinear
import PAM4D.StochasticMomentCumulant
import Mathlib.Probability.Integration

/-! The scalar characteristic functions in §§9–11. The comparison phases
can include a real probe of the original noise throughout. -/

open Filter MeasureTheory ProbabilityTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

variable {Ω ι X : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- In the manuscript the first cumulant after normalization is small,
while only the zero mode is centered exactly. -/
theorem tendsto_testedCharacteristic_of_cumulants [IsFiniteMeasure P]
    {l : Filter ι} [l.IsCountablyGenerated] {Y : ι → Ω → ℝ}
    {κ : ι → ℕ → ℝ} {v : ℝ} (hY : ∀ i, Measurable (Y i))
    (hPow : ∀ i n, Integrable (fun ω ↦ Y i ω ^ n) P)
    (hFirst : Tendsto (fun i ↦ κ i 1) l (𝓝 0))
    (hSecond : Tendsto (fun i ↦ κ i 2) l (𝓝 v))
    (hHigher : ∀ k ≥ 3, Tendsto (fun i ↦ κ i k) l (𝓝 0))
    (hMoment : ∀ i n, (∫ ω, Y i ω ^ n ∂P) =
      ∑ blocks ∈ slotPartitions n, ∏ B ∈ blocks, κ i B.card) (t : ℝ) :
    Tendsto (fun i ↦ testedCharacteristic P (Y i) t) l (𝓝 (centeredGaussianChar v t)) := by
  classical
  have hMom (n : ℕ) :
      Tendsto (fun i ↦ ∫ ω, Y i ω ^ n ∂P) l (𝓝 (gaussianFactorialMoment v n)) := by
    let c (k : ℕ) := if k = 2 then v else 0
    have hlim (k : ℕ) (hk : 0 < k) : Tendsto (fun i ↦ κ i k) l (𝓝 (c k)) := by
      by_cases h1 : k = 1
      · subst k
        simpa [c] using hFirst
      by_cases h2 : k = 2
      · simpa [c, h2] using hSecond
      · simpa [c, h2] using hHigher k (by omega)
    have hs : Tendsto (fun i ↦ ∑ blocks ∈ slotPartitions n, ∏ B ∈ blocks, κ i B.card)
        l (𝓝 (∑ blocks ∈ slotPartitions n, ∏ B ∈ blocks, c B.card)) := by
      apply tendsto_finset_sum
      intro blocks hb
      apply tendsto_finset_prod
      intro B hB
      have hBne := (Finset.mem_filter.mp (show blocks ∈ slotPartitions n from hb)).2.1 B hB
      exact hlim B.card (Finset.card_pos.mpr hBne)
    have hsum : (∑ blocks ∈ slotPartitions n, ∏ B ∈ blocks, c B.card) =
        gaussianPairMoment v n := by
      rw [gaussianPairMoment, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro blocks _
      split_ifs with h
      · rw [← Finset.prod_const]
        exact Finset.prod_congr rfl (fun B hB ↦ by simp [c, h B hB])
      · push_neg at h
        obtain ⟨B, hB, hne⟩ := h
        exact Finset.prod_eq_zero hB (by simp [c, hne])
    rw [hsum, gaussianPairMoment_eq_factorial] at hs
    simpa only [hMoment] using hs
  apply Filter.tendsto_of_subseq_tendsto
  intro index hIndex
  exact ⟨id, tendsto_testedCharacteristic_of_gaussianFactorialMoments
    (fun n ↦ hY (index n)) (fun n ↦ hPow (index n))
    (fun n ↦ (hMom n).comp hIndex) t⟩

theorem tendsto_testedCharacteristic_of_actual_cumulants [IsProbabilityMeasure P]
    {l : Filter ι} [l.IsCountablyGenerated] {Y : ι → Ω → ℝ} {v : ℝ}
    (hY : ∀ i, Measurable (Y i)) (hPow : ∀ i n, Integrable (fun ω ↦ Y i ω ^ n) P)
    (hFirst : Tendsto (fun i ↦ realTestedCumulant P (Y i) 1) l (𝓝 0))
    (hSecond : Tendsto (fun i ↦ realTestedCumulant P (Y i) 2) l (𝓝 v))
    (hHigher : ∀ k ≥ 3, Tendsto (fun i ↦ realTestedCumulant P (Y i) k) l (𝓝 0))
    (t : ℝ) :
    Tendsto (fun i ↦ testedCharacteristic P (Y i) t) l (𝓝 (centeredGaussianChar v t)) :=
  tendsto_testedCharacteristic_of_cumulants hY hPow hFirst hSecond hHigher
    (fun i n ↦ realTestedCumulant_moment (Y i) n) t

theorem tendsto_of_phase_error {l : Filter ι} {u w : ι → ℂ} {e : ι → ℝ} {z : ℂ}
    (hBound : ∀ᶠ i in l, ‖u i - w i‖ ≤ e i)
    (hError : Tendsto e l (𝓝 0)) (hLimit : Tendsto w l (𝓝 z)) :
    Tendsto u l (𝓝 z) := by
  have hd : Tendsto (fun i ↦ u i - w i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hError
      (.of_forall fun _ ↦ norm_nonneg _) hBound
  simpa only [zero_add, sub_add_cancel] using hd.add hLimit

/-- Transfer through the modified real inverse, the two nonreal inverses,
and the original real inverse. Phase comparisons require no moments of
the original real inverse. -/
theorem real_axis_characteristic {l : Filter ι}
    {originalReal originalComplex modifiedComplex modifiedReal effective : ι → ℂ}
    {originalBoundary screening modifiedBoundary terminal : ι → ℝ}
    {z : ℂ}
    (hOriginal : ∀ᶠ i in l, ‖originalReal i - originalComplex i‖ ≤ originalBoundary i)
    (hScreening : ∀ᶠ i in l, ‖originalComplex i - modifiedComplex i‖ ≤ screening i)
    (hModified : ∀ᶠ i in l, ‖modifiedComplex i - modifiedReal i‖ ≤ modifiedBoundary i)
    (hTerminal : ∀ᶠ i in l, ‖modifiedReal i - effective i‖ ≤ terminal i)
    (hOriginalRate : Tendsto originalBoundary l (𝓝 0))
    (hScreeningRate : Tendsto screening l (𝓝 0))
    (hModifiedRate : Tendsto modifiedBoundary l (𝓝 0))
    (hTerminalRate : Tendsto terminal l (𝓝 0))
    (hEffective : Tendsto effective l (𝓝 z)) :
    Tendsto originalReal l (𝓝 z) :=
  tendsto_of_phase_error hOriginal hOriginalRate <|
    tendsto_of_phase_error hScreening hScreeningRate <|
      tendsto_of_phase_error hModified hModifiedRate <|
        tendsto_of_phase_error hTerminal hTerminalRate hEffective

def independentCoefficient (b : ℝ) : ℝ := b⁻¹ ^ 2 * Real.sqrt (1 - b ^ 2)

/-- The two coefficients in the normalized kernel have total variance
factor β⁻⁴ and cross-covariance factor β⁻¹. -/
theorem mixing_variance {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    b⁻¹ ^ 2 + independentCoefficient b ^ 2 = b⁻¹ ^ 4 := by
  have hsq : 0 ≤ 1 - b ^ 2 := by nlinarith
  rw [independentCoefficient, mul_pow, Real.sq_sqrt hsq]
  field_simp
  ring

section Gaussian

variable [MeasurableSpace X] {ν : Measure X}

/-- Variance of the sum of an original-noise probe on `h` and a limiting
kernel probe induced by the diagonal Green-function test `q`. -/
def jointVariance (b : ℝ) (h q : Lp ℝ 2 ν) : ℝ :=
  ‖h‖ ^ 2 + 2 * b⁻¹ * ⟪h, q⟫_ℝ + b⁻¹ ^ 4 * ‖q‖ ^ 2

theorem jointVariance_eq_norms {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) (h q : Lp ℝ 2 ν) :
    jointVariance b h q =
      ‖h + b⁻¹ • q‖ ^ 2 + ‖independentCoefficient b • q‖ ^ 2 := by
  have hm := mixing_variance hb hb₁
  rw [jointVariance, norm_add_sq_real, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination -(‖q‖ ^ 2) * hm

theorem jointVariance_smul (b a : ℝ) (h q : Lp ℝ 2 ν) :
    jointVariance b (a • h) (a • q) = a ^ 2 * jointVariance b h q := by
  simp only [jointVariance, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- Convert the two terminal scalar RG outputs into the variance of a
joint test, allowing a vanishing localization/Fourier error. -/
theorem tendsto_joint_second_cumulant {l : Filter ι} {strength : ℝ}
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (h q : Lp ℝ 2 ν) {self cross error cumulant : ι → ℝ}
    (hSelf : Tendsto self l (𝓝 (varianceFlow strength 1 / strength ^ 2)))
    (hCross : Tendsto cross l (𝓝 (responseFlow strength 1)))
    (hError : Tendsto error l (𝓝 0))
    (hCov : ∀ᶠ i in l, cumulant i =
      ‖h‖ ^ 2 + 2 * cross i * ⟪h, q⟫_ℝ + self i * ‖q‖ ^ 2 + error i) :
    Tendsto cumulant l (𝓝 (jointVariance (beta strength) h q)) := by
  have hlim := ((tendsto_const_nhds (x := ‖h‖ ^ 2)).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hCross |>.mul
        (tendsto_const_nhds (x := ⟪h, q⟫_ℝ)))).add
      (hSelf.mul (tendsto_const_nhds (x := ‖q‖ ^ 2))) |>.add hError
  rw [varianceFlow_terminal hstrength hcrit, responseFlow_terminal hstrength hcrit, add_zero]
    at hlim
  exact hlim.congr' (hCov.mono fun _ hi ↦ hi.symm)

def gaussianProbe (W W' : WhiteNoiseLaw ν P) (b : ℝ) (h q : Lp ℝ 2 ν) (ω : Ω) : ℝ :=
  W.evaluate (h + b⁻¹ • q) ω + W'.evaluate (independentCoefficient b • q) ω

theorem gaussianProbe_eq_mixture (W W' : WhiteNoiseLaw ν P) {b : ℝ} (hb : b ≠ 0)
    (h q : Lp ℝ 2 ν) :
    gaussianProbe W W' b h q =ᵐ[P]
      (fun ω ↦ W.evaluate h ω + b⁻¹ ^ 2 *
        (b * W.evaluate q ω + Real.sqrt (1 - b ^ 2) * W'.evaluate q ω)) := by
  let a : Fin 2 → ℝ := ![1, b⁻¹]
  let f : Fin 2 → Lp ℝ 2 ν := ![h, q]
  have h₁ := W.ae_evaluate_finset_smul Finset.univ a f
  have h₂ := W'.ae_evaluate_finset_smul (Finset.univ : Finset (Fin 1))
    (fun _ ↦ independentCoefficient b) (fun _ ↦ q)
  simp [a, f, Fin.sum_univ_two] at h₁
  simp at h₂
  filter_upwards [h₁, h₂] with ω h₁ω h₂ω
  change _ = W.evaluate (h + b⁻¹ • q) ω at h₁ω
  change _ = W'.evaluate (independentCoefficient b • q) ω at h₂ω
  rw [gaussianProbe, ← h₁ω, ← h₂ω, independentCoefficient]
  field_simp
  ring

theorem gaussianProbe_sum (W W' : WhiteNoiseLaw ν P) {J : Type*} [Fintype J]
    (b : ℝ) (a : J → ℝ) (h q : J → Lp ℝ 2 ν) :
    (fun ω ↦ ∑ j, a j * gaussianProbe W W' b (h j) (q j) ω) =ᵐ[P]
      gaussianProbe W W' b (∑ j, a j • h j) (∑ j, a j • q j) := by
  have h₁ := W.ae_evaluate_finset_smul Finset.univ a (fun j ↦ h j + b⁻¹ • q j)
  have h₂ := W'.ae_evaluate_finset_smul Finset.univ a (fun j ↦ independentCoefficient b • q j)
  filter_upwards [h₁, h₂] with ω h₁ω h₂ω
  change (∑ j, a j * W.evaluate (h j + b⁻¹ • q j) ω) =
    W.evaluate (∑ j, a j • (h j + b⁻¹ • q j)) ω at h₁ω
  change (∑ j, a j * W'.evaluate (independentCoefficient b • q j) ω) =
    W'.evaluate (∑ j, a j • (independentCoefficient b • q j)) ω at h₂ω
  simp only [gaussianProbe, mul_add, Finset.sum_add_distrib, h₁ω, h₂ω]
  congr 2
  · simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- The independent-white-noise representation has the characteristic
function identified by the mixed second cumulant in §11.1. -/
theorem gaussianProbe_characteristic [IsFiniteMeasure P]
    (W W' : WhiteNoiseLaw ν P) (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) P)
    {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) (h q : Lp ℝ 2 ν) :
    testedCharacteristic P (gaussianProbe W W' b h q) 1 =
      centeredGaussianChar (jointVariance b h q) 1 := by
  let f := h + b⁻¹ • q
  let g := independentCoefficient b • q
  let phase (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)
  have hp : Measurable phase := unit_phase_lipschitz.continuous.measurable
  have hind' : IndepFun (phase ∘ W.evaluate f) (phase ∘ W'.evaluate g) P :=
    (hind f g).comp hp hp
  have hF := (hp.comp (W.measurable_evaluate f)).aemeasurable (μ := P)
  have hG := (hp.comp (W'.measurable_evaluate g)).aemeasurable (μ := P)
  calc
    _ = ∫ ω, phase (W.evaluate f ω) * phase (W'.evaluate g ω) ∂P := by
      unfold testedCharacteristic
      apply integral_congr_ae
      filter_upwards with ω
      simp [gaussianProbe, f, g, phase, add_mul, Complex.exp_add]
    _ = testedCharacteristic P (W.evaluate f) 1 *
          testedCharacteristic P (W'.evaluate g) 1 := by
      have hMap := (indepFun_iff_map_prod_eq_prod_map_map hF hG).1 hind'
      simp only [testedCharacteristic, one_mul]
      calc
        _ = ∫ z : ℂ × ℂ, z.1 * z.2
            ∂P.map (fun ω ↦ ((phase ∘ W.evaluate f) ω, (phase ∘ W'.evaluate g) ω)) :=
          (integral_map (hF.prodMk hG)
            ((continuous_fst.mul continuous_snd :
              Continuous (fun z : ℂ × ℂ ↦ z.1 * z.2))).aestronglyMeasurable).symm
        _ = _ := by
          rw [hMap]
          have hProd := integral_prod_mul
            (μ := P.map (phase ∘ W.evaluate f)) (ν := P.map (phase ∘ W'.evaluate g)) id id
          simp only [id_eq] at hProd
          rw [hProd]
          congr 1
          · exact integral_map hF continuous_id.aestronglyMeasurable
          · exact integral_map hG continuous_id.aestronglyMeasurable
    _ = _ := by
      rw [W.testedCharacteristic_evaluate, W'.testedCharacteristic_evaluate,
        jointVariance_eq_norms hb hb₁]
      unfold centeredGaussianChar
      rw [← Complex.exp_add, ← Complex.ofReal_add]
      congr 2
      change -(‖f‖ ^ 2 * 1 ^ 2) / 2 + -(‖g‖ ^ 2 * 1 ^ 2) / 2 =
        -((‖f‖ ^ 2 + ‖g‖ ^ 2) * 1 ^ 2) / 2
      ring

end Gaussian

end FixedMass
