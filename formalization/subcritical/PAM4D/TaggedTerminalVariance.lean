import PAM4D.TaggedProjectedTerminalRates
import PAM4D.UVBinaryCumulant

/-!
# Actual terminal Fourier coefficients and same-noise variance
-/

open Filter Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {L : ℝ} [Fact (0 < L)] {u : ℂ}
local notation "T" => PAMTorus L

/-- A single actual terminal Fourier coefficient, before taking its
expectation or any covariance. -/
def taggedTerminalFourierObservation4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (hm : 0 < (m*u).re) (G Q : ℂ[X]) (M n : ℕ) (k : Grid 4)
    (A : Ω → C(T,ℂ)) (ω : Ω) : ℂ :=
  let W := finiteVertex (M+1) (uvBoundedPotential (A ω) G Q) (C (angledConvolutionResolvent4 L hu huRe m hm))
  uvBoundedConvolution volume (taggedStochasticCharacter4 L (-k)) (taggedStochasticCharacter4_integrable L (-k))
    (W.coeff n (taggedStochasticCharacter4 L (-k))) 0

/-- Every retained bidegree of the actual terminal operator covariance
is the true stochastic cumulant of its two Fourier observations. -/
theorem taggedPhysicalCovarianceFourierTerminal4_coefficient (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i*u).re) (G Q : Fin 2 → ℂ[X]) {M : ℕ}
    (d : ↥(covarianceDegrees M)) (k : Fin 2 → Grid 4) (A : Ω → C(T,ℂ)) :
    taggedL1CoefficientCLM M d (taggedPhysicalCovarianceFourierTerminal4 (P := P) L hu huRe m hm G Q M k A) =
      uvOrderedCumulant P (fun i => taggedTerminalFourierObservation4 (L := L) hu huRe (m i) (hm i) (G i) (Q i)
        M (taggedTwoSlotDegreeTuple d i : ℕ) (k i) A) := by
  unfold taggedPhysicalCovarianceFourierTerminal4 taggedPhysicalStochasticTerminal4
  have hUniv : @Finset.univ (Fin 2 → Fin (M+1))
      (@Pi.instFintype (Fin 2) (fun _ => Fin (M+1)) (Classical.decEq _) (Fin.fintype 2) (fun _ => Fin.fintype _)) =
    @Finset.univ (Fin 2 → Fin (M+1))
      (@Pi.instFintype (Fin 2) (fun _ => Fin (M+1)) (instDecidableEqFin 2) (Fin.fintype 2) (fun _ => Fin.fintype _)) := by
    ext n
    simp only [Finset.mem_univ]
  rw [hUniv, taggedL1CoefficientCLM_twoSlot_sum]
  rfl

variable [IsProbabilityMeasure P]

/-- Center an actual observation with its own expectation. -/
def taggedCenterObservation4 (P : Measure Ω) (X : Ω → ℂ) (ω : Ω) : ℂ := X ω - ∫ v, X v ∂P

theorem uvOrderedCumulant_two_centered_mul (X Y : Ω → ℂ)
    (hX : Integrable X P) (hY : Integrable Y P) (hXY : Integrable (fun ω => X ω * Y ω) P) :
    uvOrderedCumulant P ![X,Y] =
      ∫ ω, taggedCenterObservation4 P X ω * taggedCenterObservation4 P Y ω ∂P := by
  let a := ∫ ω, X ω ∂P
  let b := ∫ ω, Y ω ∂P
  rw [uvOrderedCumulant_two]
  change (∫ ω, X ω * Y ω ∂P) - a*b = ∫ ω, (X ω-a) * (Y ω-b) ∂P
  have h : (fun ω => (X ω-a) * (Y ω-b)) = fun ω =>
      (X ω*Y ω - X ω*b) - a*Y ω + a*b := funext fun _ => by ring
  have h₁ : (∫ ω, X ω*Y ω-X ω*b ∂P) =
      (∫ ω, X ω*Y ω ∂P) - ∫ ω, X ω*b ∂P := integral_sub hXY (hX.mul_const b)
  have h₂ : (∫ ω, X ω*Y ω-X ω*b-a*Y ω ∂P) =
      (∫ ω, X ω*Y ω-X ω*b ∂P) - ∫ ω, a*Y ω ∂P :=
    integral_sub (hXY.sub (hX.mul_const b)) (hY.const_mul a)
  have h₃ : (∫ ω, X ω*Y ω-X ω*b-a*Y ω+a*b ∂P) =
      (∫ ω, X ω*Y ω-X ω*b-a*Y ω ∂P) + ∫ _ : Ω, a*b ∂P :=
    integral_add ((hXY.sub (hX.mul_const b)).sub (hY.const_mul a)) (integrable_const _)
  rw [h,h₃,h₂,h₁,integral_mul_const,integral_const_mul,integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    ← show a = ∫ ω, X ω ∂P from rfl, ← show b = ∫ ω, Y ω ∂P from rfl]
  ring

/-- The polarization error of four tagged models costs the sum of their
norm errors against one shared reference. -/
theorem taggedL1_polarization_norm_le {M : ℕ} (a b c d ref : TaggedL1Algebra M)
    {E₀ E₁ E₂ E₃ : ℝ} (ha : ‖a-ref‖ ≤ E₀) (hb : ‖b-ref‖ ≤ E₁)
    (hc : ‖c-ref‖ ≤ E₂) (hd : ‖d-ref‖ ≤ E₃) : ‖a-b-c+d‖ ≤ E₀+E₁+E₂+E₃ := by
  have h : a-b-c+d = (a-ref)-(b-ref)-(c-ref)+(d-ref) := by abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb)) hc)) hd)

omit [IsProbabilityMeasure P] in
/-- For common-noise centered observations, the retained diagonal
coefficient of the four physical covariance arrays gives their
squared `L²` difference, with the sum of the four comparison errors.
The two observations can come from distinct masses or cutoffs. -/
theorem taggedTerminalCenteredVariance_rate {M d : ℕ} (hd : 2*d ≤ M)
    {X Y : ℕ → Ω → ℂ} (ref : TaggedL1Algebra M) {E₀ E₁ E₂ E₃ : ℝ}
    (hXX : Integrable (fun ω => X d ω * star (X d ω)) P)
    (hXY : Integrable (fun ω => X d ω * star (Y d ω)) P)
    (hYX : Integrable (fun ω => Y d ω * star (X d ω)) P)
    (hYY : Integrable (fun ω => Y d ω * star (Y d ω)) P)
    (ha : ‖taggedL1Mk M (taggedCovariancePoly P M X X)-ref‖ ≤ E₀)
    (hb : ‖taggedL1Mk M (taggedCovariancePoly P M X Y)-ref‖ ≤ E₁)
    (hc : ‖taggedL1Mk M (taggedCovariancePoly P M Y X)-ref‖ ≤ E₂)
    (he : ‖taggedL1Mk M (taggedCovariancePoly P M Y Y)-ref‖ ≤ E₃) :
    (∫ ω, ‖X d ω-Y d ω‖^2 ∂P) ≤ E₀+E₁+E₂+E₃ := by
  let S := taggedCovariancePoly P M X X - taggedCovariancePoly P M X Y -
    taggedCovariancePoly P M Y X + taggedCovariancePoly P M Y Y
  let q : ↥(covarianceDegrees M) := ⟨(d,d),mem_covarianceDegrees.mpr (by omega)⟩
  have h := taggedL1CoefficientCLM_norm_le q (taggedL1Mk M S)
  have hVar : taggedL1CoefficientCLM M q (taggedL1Mk M S) =
      ((∫ ω, ‖X d ω-Y d ω‖^2 ∂P : ℝ) : ℂ) := by
    rw [taggedL1CoefficientCLM_mk]
    exact coeff_taggedCovariance_variance hd hXX hXY hYX hYY
  rw [hVar, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))] at h
  refine h.trans ?_
  simp only [S,map_add,map_sub]
  exact taggedL1_polarization_norm_le _ _ _ _ ref ha hb hc he

set_option maxHeartbeats 650000 in
/-- The actual terminal Fourier observation has a measurable polynomial
moment envelope for the common continuous sample. -/
theorem taggedTerminalFourierObservation4_enveloped (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (hm : 0 < (m*u).re) (G Q : ℂ[X]) (M n : ℕ) (hn : n ≤ M) (k : Grid 4)
    (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A) :
    MomentEnveloped (fun ω => 1 + ‖A ω‖) (taggedTerminalFourierObservation4 (L := L) hu huRe m hm G Q M n k A) := by
  let R := C(T,ℂ) →L[ℂ] C(T,ℂ)
  let K : R := angledConvolutionResolvent4 L hu huRe m hm
  let χ := taggedStochasticCharacter4 L (-k)
  let F : R →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ (0 : T)).comp
    ((uvBoundedConvolution volume χ (taggedStochasticCharacter4_integrable L (-k))).comp
      (ContinuousLinearMap.apply ℂ C(T,ℂ) χ))
  let G₀ (a : C(T,ℂ)) := (finiteVertex (M+1) (uvBoundedPotential a G Q) (C K)).coeff n
  have h := uvBoundedVertexCoefficient_local_envelope G Q M (fun _ => K) (fun _ => 0)
    (s := 0) (ε := 1) (k := 1+‖K‖) (h := 1) (le_add_of_nonneg_right (norm_nonneg _)) le_rfl
      (fun _ _ => le_add_of_nonneg_left zero_le_one) (fun _ _ => by simp)
  have hC : Continuous G₀ := (h.1 0 n).1
  obtain ⟨c,hc,d,hd⟩ := h.2
  have hBound (a : C(T,ℂ)) : ‖G₀ a‖ ≤ c * (1+‖a‖)^d :=
    (hd 0 (Metric.mem_ball_self (by norm_num)) a n hn).1
  refine ⟨((F.continuous.comp hC).comp_stronglyMeasurable hA).measurable, ‖F‖*c, by positivity, d, fun ω => ?_⟩
  change ‖F (G₀ (A ω))‖ ≤ _
  exact ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBound (A ω)) (norm_nonneg _))).trans_eq
    (mul_assoc _ _ _).symm

structure TaggedTerminalFourierSystem4 (u : ℂ) where
  mass : ℂ
  massSector : 0 < (mass*u).re
  linear : ℂ[X]
  bare : ℂ[X]
  mode : Grid 4

def TaggedTerminalFourierSystem4.observation (K : TaggedTerminalFourierSystem4 u)
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (M n : ℕ) (A : Ω → C(T,ℂ)) : Ω → ℂ :=
  taggedTerminalFourierObservation4 (L := L) hu huRe K.mass K.massSector K.linear K.bare M n K.mode A

/-- Physical two-slot terminal covariance of two actual Fourier test
systems, using the common sample and the single Haar normalization. -/
def taggedTerminalFourierSystemPair4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (X Y : TaggedTerminalFourierSystem4 u) (M : ℕ) (A : Ω → C(T,ℂ)) : TaggedL1Algebra M :=
  ((L^4 : ℝ)⁻¹) • taggedPhysicalCovarianceFourierTerminal4 (P := P) L hu huRe ![X.mass,Y.mass]
    (fun i => by fin_cases i <;> first | exact X.massSector | exact Y.massSector)
    ![X.linear,Y.linear] ![X.bare,Y.bare] M ![X.mode,Y.mode] A

omit [IsProbabilityMeasure P] in
private theorem taggedTerminalFourierSystemPair4_diagonal (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (X Y : TaggedTerminalFourierSystem4 u) {M d : ℕ} (h : 2*d ≤ M) (A : Ω → C(T,ℂ)) :
    taggedL1CoefficientCLM M ⟨(d,d),mem_covarianceDegrees.mpr (by omega)⟩
      (taggedTerminalFourierSystemPair4 (P := P) hu huRe X Y M A) = ((L^4 : ℝ)⁻¹) •
      uvOrderedCumulant P ![X.observation hu huRe M d A,Y.observation hu huRe M d A] := by
  let q : ↥(covarianceDegrees M) := ⟨(d,d),mem_covarianceDegrees.mpr (by omega)⟩
  unfold taggedTerminalFourierSystemPair4
  change ((taggedL1CoefficientCLM M q).restrictScalars ℝ) (((L^4 : ℝ)⁻¹) • _) = _
  rw [map_smul]
  change ((L^4 : ℝ)⁻¹) • taggedL1CoefficientCLM M q (taggedPhysicalCovarianceFourierTerminal4 (P := P)
    L hu huRe ![X.mass,Y.mass] _ ![X.linear,Y.linear] ![X.bare,Y.bare] M ![X.mode,Y.mode] A) = _
  rw [taggedPhysicalCovarianceFourierTerminal4_coefficient]
  congr 1
  apply congrArg (uvOrderedCumulant P)
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 1000000 in
/-- Compare the normalized same-noise variance of two actual terminal
Fourier coefficients using all four physical tagged covariance errors.
The second-slot realization may use any system whose terminal sample
output is the conjugated Fourier observation. -/
theorem taggedTerminalFourierSystemVariance_rate (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (X Y Xstar Ystar : TaggedTerminalFourierSystem4 u) {M d : ℕ} (h : 2*d ≤ M)
    (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A) (hMom : ∀ n : ℕ, Integrable (fun ω => (1+‖A ω‖)^n) P)
    (hXstar : Xstar.observation hu huRe M d A =ᵐ[P] fun ω => star (X.observation hu huRe M d A ω))
    (hYstar : Ystar.observation hu huRe M d A =ᵐ[P] fun ω => star (Y.observation hu huRe M d A ω))
    (ref : TaggedL1Algebra M) {E₀ E₁ E₂ E₃ : ℝ}
    (ha : ‖taggedTerminalFourierSystemPair4 (P := P) hu huRe X Xstar M A-ref‖ ≤ E₀)
    (hb : ‖taggedTerminalFourierSystemPair4 (P := P) hu huRe X Ystar M A-ref‖ ≤ E₁)
    (hc : ‖taggedTerminalFourierSystemPair4 (P := P) hu huRe Y Xstar M A-ref‖ ≤ E₂)
    (he : ‖taggedTerminalFourierSystemPair4 (P := P) hu huRe Y Ystar M A-ref‖ ≤ E₃) :
    let F := taggedCenterObservation4 P (X.observation hu huRe M d A)
    let G := taggedCenterObservation4 P (Y.observation hu huRe M d A)
    (L^4)⁻¹ * (∫ ω, ‖F ω-G ω‖^2 ∂P) ≤ E₀+E₁+E₂+E₃ := by
  intro F G
  let obs (U : TaggedTerminalFourierSystem4 u) := U.observation hu huRe M d A
  let B (ω : Ω) := 1+‖A ω‖
  have hB (ω : Ω) : 1 ≤ B ω := le_add_of_nonneg_right (norm_nonneg _)
  let S := momentEnvelopeAlgebra B hB
  have hObs (U : TaggedTerminalFourierSystem4 u) : obs U ∈ S :=
    taggedTerminalFourierObservation4_enveloped hu huRe U.mass U.massSector U.linear U.bare M d (by omega) U.mode A hA
  have hCenter (U : TaggedTerminalFourierSystem4 u) : taggedCenterObservation4 P (obs U) ∈ S :=
    S.sub_mem (hObs U) (S.algebraMap_mem (∫ ω, obs U ω ∂P))
  have hStarCenter (U V : TaggedTerminalFourierSystem4 u) (hStar : obs V =ᵐ[P] fun ω => star (obs U ω)) :
      taggedCenterObservation4 P (obs V) =ᵐ[P] fun ω => star (taggedCenterObservation4 P (obs U) ω) := by
    have hMean : (∫ ω, obs V ω ∂P) = star (∫ ω, obs U ω ∂P) :=
      (integral_congr_ae hStar).trans integral_conj
    filter_upwards [hStar] with ω hω
    change (obs V ω - ∫ v, obs V v ∂P) = star (obs U ω - ∫ v, obs U v ∂P)
    rw [hω,hMean,star_sub]
  have hCenterPair (U V W : TaggedTerminalFourierSystem4 u) (hStar : obs W =ᵐ[P] fun ω => star (obs V ω)) :
      Integrable (fun ω => taggedCenterObservation4 P (obs U) ω * star (taggedCenterObservation4 P (obs V) ω)) P :=
    (momentEnveloped_integrable hMom (S.mul_mem (hCenter U) (hCenter W))).congr
      ((Filter.EventuallyEq.rfl : taggedCenterObservation4 P (obs U) =ᵐ[P] taggedCenterObservation4 P (obs U)).mul
        (hStarCenter V W hStar))
  let q : ↥(covarianceDegrees M) := ⟨(d,d),mem_covarianceDegrees.mpr (by omega)⟩
  have hPair (U V W : TaggedTerminalFourierSystem4 u) (hStar : obs W =ᵐ[P] fun ω => star (obs V ω)) :
      taggedL1CoefficientCLM M q (taggedTerminalFourierSystemPair4 (P := P) hu huRe U W M A) =
        ((L^4 : ℝ)⁻¹) • mixedCovariance P (taggedCenterObservation4 P (obs U)) (taggedCenterObservation4 P (obs V)) := by
    rw [taggedTerminalFourierSystemPair4_diagonal hu huRe U W h, uvOrderedCumulant_two_centered_mul]
    · apply congrArg (((L^4 : ℝ)⁻¹) • ·)
      apply integral_congr_ae
      filter_upwards [hStarCenter V W hStar] with ω hω
      change taggedCenterObservation4 P (obs U) ω * taggedCenterObservation4 P (obs W) ω =
        taggedCenterObservation4 P (obs U) ω * star (taggedCenterObservation4 P (obs V) ω)
      exact congrArg (taggedCenterObservation4 P (obs U) ω * ·) hω
    · exact momentEnveloped_integrable hMom (hObs U)
    · exact momentEnveloped_integrable hMom (hObs W)
    · exact momentEnveloped_integrable hMom (S.mul_mem (hObs U) (hObs W))
  have hXX : Integrable (fun ω => F ω*star (F ω)) P := hCenterPair X X Xstar hXstar
  have hXY : Integrable (fun ω => F ω*star (G ω)) P := hCenterPair X Y Ystar hYstar
  have hYX : Integrable (fun ω => G ω*star (F ω)) P := hCenterPair Y X Xstar hXstar
  have hYY : Integrable (fun ω => G ω*star (G ω)) P := hCenterPair Y Y Ystar hYstar
  have hRate := (taggedL1CoefficientCLM_norm_le q (_ - _ - _ + _)).trans
    (taggedL1_polarization_norm_le _ _ _ _ ref ha hb hc he)
  rw [map_add,map_sub,map_sub,hPair X X Xstar hXstar,hPair X Y Ystar hYstar,hPair Y X Xstar hXstar,
    hPair Y Y Ystar hYstar,← smul_sub,← smul_sub,← smul_add,mixedCovariance_difference hXX hXY hYX hYY,
    norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (L^4)⁻¹),
    Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))] at hRate
  exact hRate

end PAM4D
