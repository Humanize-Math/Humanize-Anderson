import PAM4D.GaussianFieldPairing
import PAM4D.TorusGaussianCoordinateTransfer
import PAM4D.BridgeFourierElement

/-! Finite Hilbert-pairing laws of the actual fixed-period and whole-space Gaussian Fourier fields. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

section KernelLaw

variable {Ω X D J : Type*} {I : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace D]
variable {P : Measure Ω} {ρ : Measure X} {ν : Measure D}
variable [SFinite P] [SFinite ρ] [SFinite ν] [MeasureTheory.IsSeparable ρ] [MeasureTheory.IsSeparable ν]

local instance : MeasurableSpace (Lp ℝ 2 ρ) := borel _
local instance : BorelSpace (Lp ℝ 2 ρ) := ⟨rfl⟩
local instance : MeasurableSpace (Lp ℝ 2 ν) := borel _
local instance : BorelSpace (Lp ℝ 2 ν) := ⟨rfl⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Put the deterministic integrated response into the same noise space
that gives the joint law of any number of Hilbert-space observations. -/
def weightedGaussianKernelPairResponse (F : D → Lp ℝ 2 ρ) (w : D → ℝ)
    (a : Lp ℝ 2 ν) : Lp ℝ 2 ρ := ∫ d, (a d * w d) • F d ∂ν

set_option maxHeartbeats 650000 in
theorem WhiteNoiseLaw.weightedL2_kernel_finite_pairingLaw (W : WhiteNoiseLaw ρ P) [Fintype I]
    (F : J → D × X → ℝ) (hF : ∀ j, Measurable (F j))
    (hM : ∀ j d, MemLp (fun x ↦ F j (d,x)) 2 ρ)
    (Z : J → D × Ω → ℝ) (hZ : ∀ j, Measurable (Z j))
    (hZe : ∀ j d, (fun ω ↦ Z j (d,ω)) =ᵐ[P] W.evaluate ((hM j d).toLp (fun x ↦ F j (d,x))))
    {C : ℝ≥0∞} (hC : C < ∞)
    (hEnergy : ∀ j d, (∫⁻ ω, ENNReal.ofReal (Z j (d,ω)^2) ∂P) ≤ C)
    (w : D → ℝ) (hw : Measurable w) (hwi : Integrable (fun d ↦ w d ^ 2) ν)
    (G : Ω → J → Lp ℝ 2 ν) (hGmeas : ∀ j, Measurable (fun ω ↦ G ω j))
    (hG : ∀ᵐ ω ∂P, ∀ j, ⇑(G ω j) =ᵐ[ν] fun d ↦ w d * Z j (d,ω))
    (ind : I → J) (a : I → Lp ℝ 2 ν) :
    let b (i : I) := weightedGaussianKernelPairResponse (fun d ↦ (hM (ind i) d).toLp
      (fun x ↦ F (ind i) (d,x))) w (a i)
    (fun ω i ↦ ⟪a i, G ω (ind i)⟫_ℝ) =ᵐ[P] (fun ω i ↦ W.evaluate (b i) ω) ∧
    ∃ (d : ℕ) (A : I → Fin d → ℝ),
      P.map (fun ω i ↦ ⟪a i, G ω (ind i)⟫_ℝ) =
        (uvGaussianArray (ι := Fin d)).map (fun x i ↦ ∑ k : Fin d, A i k * x k) ∧
      ∀ i j, (∑ k : Fin d, A i k * A j k) = ⟪b i, b j⟫_ℝ := by
  intro b
  let R (j : J) (d : D) := (hM j d).toLp (fun x ↦ F j (d,x))
  have hRM (j : J) : StronglyMeasurable (R j) := (measurable_realL2_of_kernel (hF j) (hM j)).stronglyMeasurable
  have hRB (j : J) (d : D) : ‖R j d‖ ≤ Real.sqrt C.toReal := by
    have h := hEnergy j d
    rw [W.jointEvaluation_lintegral_sq (R j d) _ (hZe j d)] at h
    have h' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hC.ne).mpr h
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ← Real.sq_sqrt ENNReal.toReal_nonneg] at h'
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp h'
  have hwi' : MemLp w 2 ν := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr hwi
  have h₀ (i : I) : (fun ω ↦ ⟪a i, G ω (ind i)⟫_ℝ) =ᵐ[P] W.evaluate (b i) :=
    W.weightedL2_pairing_of_bounded (R (ind i)) (hRM (ind i)) (hRB (ind i)) (Z (ind i))
      (hZ (ind i)) (hZe (ind i)) w hw hwi' (fun ω ↦ G ω (ind i)) (hGmeas (ind i)).stronglyMeasurable
      (hG.mono fun ω hω ↦ hω (ind i)) (a i)
  have hEq : (fun ω i ↦ ⟪a i, G ω (ind i)⟫_ℝ) =ᵐ[P] (fun ω i ↦ W.evaluate (b i) ω) := by
    filter_upwards [ae_all_iff.mpr h₀] with ω hω
    exact funext hω
  obtain ⟨r,A,hLaw,hCov⟩ := W.finiteLaw b
  exact ⟨hEq,r,A,(Measure.map_congr hEq).trans hLaw,hCov⟩

end KernelLaw

section WholeSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
variable {α p β T B : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (hβ : 0 < β) (hT : 0 ≤ T)
variable (hB₀ : 0 ≤ B) {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ t, |χ t| ≤ B)

def wholeGaussianPairResponse (im : Bool) (a : WholeGaussianH7Part) : Lp ℝ 2 (volume : Measure (Coordinates 4)) :=
  weightedGaussianKernelPairResponse (fun ξ ↦
    (wholeGaussianFourierResponse_memLp hα hp hβ hT hB₀ hχ hB im ξ).toLp
      (testedWholeHeatResponse β T (wholeGaussianFourierTest α p χ im ξ))) wholeGaussianH7Weight a

set_option maxHeartbeats 650000 in
/-- The actual weighted whole-space Gaussian Fourier field, with every
finite family of Hilbert pairings represented by one common white noise. -/
theorem exists_wholeGaussianH7_with_pairing_law (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P) :
    ∃ (G : Ω → BridgeH7), Measurable G ∧
      ∀ {I : Type} [Fintype I] (im : I → Bool) (a : I → WholeGaussianH7Part),
        let b (i : I) := wholeGaussianPairResponse hα hp hβ hT hB₀ hχ hB (im i) (a i)
        (fun ω i ↦ ⟪a i, G ω (im i)⟫_ℝ) =ᵐ[P] (fun ω i ↦ W.evaluate (b i) ω) ∧
        ∃ (d : ℕ) (A : I → Fin d → ℝ),
          P.map (fun ω i ↦ ⟪a i, G ω (im i)⟫_ℝ) =
            (uvGaussianArray (ι := Fin d)).map (fun x i ↦ ∑ k : Fin d, A i k * x k) ∧
          ∀ i j, (∑ k : Fin d, A i k * A j k) = ⟪b i,b j⟫_ℝ := by
  obtain ⟨Z,G,hZ,hGM,hZe,hG⟩ := exists_wholeGaussianH7 W hα hp hβ hT hB₀ hχ hB
  refine ⟨G,hGM,?_⟩
  intro I _ im a
  let F (im : Bool) (z : WholeFrequency9 × Coordinates 4) :=
    testedWholeHeatResponse β T (wholeGaussianFourierTest α p χ im z.1) z.2
  have hF (im : Bool) : Measurable (F im) := testedWholeHeatResponse_measurable_family
    (wholeGaussianFourierTest_measurable α (zero_le_one.trans hp) hχ im)
  let hLp := wholeGaussianFourierResponse_memLp hα hp hβ hT hB₀ hχ hB
  let C := ENNReal.ofReal (T * (T * B)) * ((ENNReal.ofReal T) ^ 2 *
      ENNReal.ofReal (∫ x, B * wholeGaussianWeight α p x))
  have hC : C < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
  have hE (im : Bool) (ξ : WholeFrequency9) : (∫⁻ ω, ENNReal.ofReal (Z im (ξ,ω)^2) ∂P) ≤ C := by
    rw [W.jointEvaluation_lintegral_sq ((hLp im ξ).toLp (fun x ↦ F im (ξ,x))) _ (hZe im ξ), lp_two_lintegral]
    refine (le_of_eq (lintegral_congr_ae ?_)).trans
      (wholeGaussianFourierResponse_lintegral_sq_bound hα hp hβ hT hB₀ hB im ξ)
    exact ((hLp im ξ).coeFn_toLp).mono fun x hx ↦ by
      change ENNReal.ofReal (‖((hLp im ξ).toLp (fun x ↦ F im (ξ,x))) x‖^2) =
        ENNReal.ofReal (testedWholeHeatResponse β T (wholeGaussianFourierTest α p χ im ξ) x ^2)
      rw [show ((hLp im ξ).toLp (fun x ↦ F im (ξ,x))) x = _ from hx,Real.norm_eq_abs,sq_abs]
  exact W.weightedL2_kernel_finite_pairingLaw F hF hLp Z hZ hZe hC hE wholeGaussianH7Weight
    wholeGaussianH7Weight_measurable wholeGaussianH7Weight_sq_integrable G
    (fun im ↦ (measurable_pi_apply im).comp hGM) hG im a

end WholeSpace

section FixedTorus

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
variable {L : ℝ} [Fact (0 < L)]
variable {β T B : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B)
variable {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ t, |χ t| ≤ B)

local instance : SFinite torusRealTimeFrequencyMeasure := by unfold torusRealTimeFrequencyMeasure; infer_instance
local instance : MeasureTheory.IsSeparable torusRealTimeFrequencyMeasure := by
  unfold torusRealTimeFrequencyMeasure
  infer_instance

def torusRealTimeGaussianPairResponse (im : Bool) (a : TorusRealTimeH7Part) :
    Lp ℝ 2 (volume : Measure (PAMTorus L)) :=
  weightedGaussianKernelPairResponse (fun ξ ↦
    (torusRealTimeFourierResponse_memLp (L := L) hβ hT hB₀ hχ hB im ξ).toLp
      (testedTorusHeatResponse β T (torusRealTimeFourierTest χ im ξ))) (torusRealTimeH7Weight L) a

set_option maxHeartbeats 650000 in
/-- The actual fixed-period Gaussian field and its Hilbert-pairing law in
continuous angular time frequency. -/
theorem exists_torusRealTimeH7_with_pairing_law (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) :
    ∃ (G : Ω → Bool → TorusRealTimeH7Part), Measurable G ∧
      ∀ {I : Type} [Fintype I] (im : I → Bool) (a : I → TorusRealTimeH7Part),
        let b (i : I) := torusRealTimeGaussianPairResponse (L := L) hβ hT hB₀ hχ hB (im i) (a i)
        (fun ω i ↦ ⟪a i, G ω (im i)⟫_ℝ) =ᵐ[P] (fun ω i ↦ W.evaluate (b i) ω) ∧
        ∃ (d : ℕ) (A : I → Fin d → ℝ),
          P.map (fun ω i ↦ ⟪a i, G ω (im i)⟫_ℝ) =
            (uvGaussianArray (ι := Fin d)).map (fun x i ↦ ∑ k : Fin d, A i k * x k) ∧
          ∀ i j, (∑ k : Fin d, A i k * A j k) = ⟪b i,b j⟫_ℝ := by
  obtain ⟨Z,G,hZ,hGM,hZe,hG⟩ := exists_torusRealTimeH7 W hβ hT hB₀ hχ hB hL
  refine ⟨G,hGM,?_⟩
  intro I _ im a
  let F (im : Bool) (z : TorusRealTimeFrequency × PAMTorus L) :=
    testedTorusHeatResponse β T (torusRealTimeFourierTest χ im z.1) z.2
  have hF (im : Bool) : Measurable (F im) := testedTorusHeatResponse_measurable_family
    (torusRealTimeFourierTest_measurable_family hχ im)
  let hLp := torusRealTimeFourierResponse_memLp (L := L) hβ hT hB₀ hχ hB
  have hE (im : Bool) (ξ : TorusRealTimeFrequency) : (∫⁻ ω, ENNReal.ofReal (Z im (ξ,ω)^2) ∂P) ≤
      ENNReal.ofReal (L ^ 4 * (T * (T * B)) ^ 2) := by
    exact (le_of_eq (lintegral_congr_ae ((hZe im ξ).mono fun ω hω ↦ by
      exact congrArg (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) hω))).trans
      (torusRealTimeGaussianFourierPart_lintegral_sq_le W hβ hT hB₀ hχ hB im ξ)
  exact W.weightedL2_kernel_finite_pairingLaw F hF hLp Z hZ hZe ENNReal.ofReal_lt_top hE (torusRealTimeH7Weight L)
    (torusRealTimeH7Weight_measurable L) (torusRealTimeH7Weight_sq_integrable hL) G
    (fun im ↦ (measurable_pi_apply im).comp hGM) hG im a

end FixedTorus

end PAM4D
