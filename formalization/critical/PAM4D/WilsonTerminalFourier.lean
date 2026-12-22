import PAM4D.WilsonFourierArity
import PAM4D.WilsonSectorDensityContinuity

/-! Fourier testing of the smoothed endpoint density at general bounded
Green operators, including the terminal mixed-sector Green. -/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T,ℂ) →L[ℂ] C(T,ℂ)

theorem wilsonSmoothedOperatorEndpoint_prod_integral_fourier {t : ℝ} (ht : 0 < t)
    (U : Op) (k l : Grid 4) :
    (∫ p : T × T, (compactTorusCharacter L k p.1 * compactTorusCharacter L l p.2) *
      uvBoundedComplexHeatConvolution L (t:ℂ) ht (U (uvArityRightHeatProfile4 ht p.2)) p.1
      ∂(volume.prod volume)) =
      (wilsonExteriorHeatMultiplier L t k * wilsonExteriorHeatMultiplier L t l) *
        ∫ x, compactTorusCharacter L k x * U (taggedStochasticCharacter4 L l) x := by
  let F := uvArityRightHeatProfile4 (L := L) ht
  let S := uvBoundedComplexHeatConvolution L (t:ℂ) ht
  let a := compactTorusCharacter L k
  let b := compactTorusCharacter L l
  have ha := compactTorusCharacter_continuous L k
  have hb := compactTorusCharacter_continuous L l
  have hF : Continuous F := uvArityRightHeatProfile4_continuous ht
  have hCont : Continuous (fun p : T × T ↦ (a p.1 * b p.2) * S (U (F p.2)) p.1) :=
    ((ha.comp continuous_fst).mul (hb.comp continuous_snd)).mul
      (continuous_eval.comp (((S.continuous.comp (U.continuous.comp hF)).comp continuous_snd).prodMk continuous_fst))
  change (∫ p : T × T, (a p.1 * b p.2) * S (U (F p.2)) p.1 ∂(volume.prod volume)) = _
  rw [integral_prod _ (hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hRight (x : T) : (∫ y, (a x * b y) * S (U (F y)) x) =
      wilsonExteriorHeatMultiplier L t l * (a x * S (U (taggedStochasticCharacter4 L l)) x) := by
    let E := (ContinuousMap.evalCLM ℂ x).comp (S.comp U)
    have hI : Integrable (fun y ↦ b y • F y) :=
      (hb.smul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = a x * ∫ y, E (b y • F y) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun y ↦ by
          simp only [E,map_smul,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,smul_eq_mul,mul_assoc]
      _ = a x * E (wilsonExteriorHeatMultiplier L t l • taggedStochasticCharacter4 L l) := by
        rw [E.integral_comp_comm hI,wilsonRightHeatProfile_fourier ht l]
      _ = _ := by
        simp only [E,map_smul,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,smul_eq_mul]
        ring
  simp_rw [hRight,integral_const_mul]
  rw [uvBoundedComplexHeatConvolution_real_fourier ht (U (taggedStochasticCharacter4 L l)) k]
  ring

def wilsonOperatorFourierObservation (U : Op) (k l : Grid 4) : ℂ :=
  ∫ x, compactTorusCharacter L k x * U (taggedStochasticCharacter4 L l) x

set_option maxHeartbeats 1300000 in
/-- The tested stochastic density is the same cumulant of actual
operator Fourier observations with an exterior heat factor per endpoint. -/
theorem wilsonStochasticOperatorEndpoints_fourier_test {t : ℝ} (ht : 0 < t)
    (U : V → Ω → Op) (hU : ∀ i, StronglyMeasurable (U i))
    (B : Ω → ℝ) (hB : ∀ ω, 0 ≤ B ω) (hPow : ∀ n : ℕ, Integrable (fun ω ↦ B ω^n) P)
    (hBound : ∀ i ω, ‖U i ω‖ ≤ B ω) (k l : V → Grid 4) :
    stationaryEndpointFourier (L := L) (wilsonExteriorFourierModes k l)
      (wilsonStochasticOperatorEndpoints (L := L) (P := P) ht U) =
      (∏ i, wilsonExteriorHeatMultiplier L t (k i) * wilsonExteriorHeatMultiplier L t (l i)) *
        uvOrderedCumulant P (fun i ω ↦ wilsonOperatorFourierObservation (L := L) (U i ω) (k i) (l i)) := by
  let e := wilsonExteriorPairing (V := V) (X := T)
  let S := uvBoundedComplexHeatConvolution L (t:ℂ) ht
  let f := uvArityRightHeatProfile4 (L := L) ht
  let F (i : V) (z : T × T) (ω : Ω) : ℂ := S (U i ω (f z.2)) z.1
  let J (i : V) (z : T × T) := compactTorusCharacter L (k i) z.1 * compactTorusCharacter L (l i) z.2
  let X (i : V) (z : T × T) (ω : Ω) := J i z * F i z ω
  let ν : Measure (T × T) := volume.prod volume
  have hf : Continuous f := wilsonEndpointRightHeat_continuous ht
  obtain ⟨R,hR⟩ := (isCompact_univ (X := T)).exists_bound_of_continuousOn hf.continuousOn
  let D := max R 0
  have hD₀ : 0 ≤ D := le_max_right _ _
  have hD (z : T) : ‖f z‖ ≤ D := (hR z (Set.mem_univ _)).trans (le_max_left _ _)
  have hX (i : V) : Measurable (uncurry (X i)) := by
    have hEval : Continuous (fun q : Op × C(T,ℂ) ↦ q.1 q.2) := isBoundedBilinearMap_apply.continuous
    have hU₀ : StronglyMeasurable (fun z : (T × T) × Ω ↦ U i z.2) :=
      (hU i).comp_measurable measurable_snd
    have hf₀ : StronglyMeasurable (fun z : (T × T) × Ω ↦ f z.1.2) :=
      hf.stronglyMeasurable.comp_measurable (measurable_snd.comp measurable_fst)
    have hV : StronglyMeasurable (fun z : (T × T) × Ω ↦ U i z.2 (f z.1.2)) :=
      hEval.comp_stronglyMeasurable (hU₀.prodMk hf₀)
    have hx : StronglyMeasurable (fun z : (T × T) × Ω ↦ z.1.1) :=
      (measurable_fst.comp measurable_fst).stronglyMeasurable
    have hW : Measurable (fun z : (T × T) × Ω ↦ S (U i z.2 (f z.1.2)) z.1.1) :=
      (continuous_eval.comp_stronglyMeasurable ((S.continuous.comp_stronglyMeasurable hV).prodMk hx)).measurable
    have hJ : Measurable (J i) := ((compactTorusCharacter_measurable L (k i)).comp measurable_fst).mul
      ((compactTorusCharacter_measurable L (l i)).comp measurable_snd)
    exact (hJ.comp measurable_fst).mul hW
  have hXB (i : V) (z : T × T) (ω : Ω) : ‖X i z ω‖ ≤ (‖S‖ * D) * B ω := by
    simp only [X,J,norm_mul,compactTorusCharacter_norm,one_mul]
    have hEval (T₀ : Op) (v : C(T,ℂ)) (x : T) : ‖T₀ v x‖ ≤ ‖T₀‖ * ‖v‖ :=
      ((T₀ v).norm_coe_le_norm x).trans (T₀.le_opNorm v)
    exact ((hEval S _ _).trans (mul_le_mul_of_nonneg_left
      ((U i ω).le_opNorm _ |>.trans (mul_le_mul (hBound i ω) (hD _) (norm_nonneg _) (hB ω)))
      (norm_nonneg _))).trans_eq (by ring)
  letI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hInt (p : Setoid V) (z : Quotient p) : Integrable
      (fun q : (UVDependentBlock p z → T × T) × Ω ↦ ∏ i : UVDependentBlock p z, X i.1 (q.1 i) q.2)
      ((Measure.pi (fun _ : UVDependentBlock p z ↦ ν)).prod P) :=
    integrable_product_under_power_envelope (fun _ : UVDependentBlock p z ↦ ν)
      (fun i ↦ X i.1) (fun i ↦ hX i.1) B hPow (fun _ ↦ ‖S‖ * D) (fun _ ↦ 1)
      (fun i q ω ↦ by simpa only [pow_one] using hXB i.1 q ω)
  let Y (z : V × Bool → T) :=
    (∏ i, compactTorusCharacter L (wilsonExteriorFourierModes k l i) (z i)) *
      wilsonStochasticOperatorEndpoints (P := P) ht U z
  change (∫ z, Y z) = _
  rw [← wilsonExteriorPairing_volume_preserving.integral_comp' Y,volume_pi]
  change (∫ z : V → T × T, Y (e z) ∂Measure.pi (fun _ : V ↦ ν)) = _
  have hY (z : V → T × T) : Y (e z) = uvOrderedCumulant P (fun i ↦ X i (z i)) := by
    have hJ : (∏ i, compactTorusCharacter L (wilsonExteriorFourierModes k l i) ((e z) i)) =
        ∏ i, J i (z i) := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.prod_bool]
      exact mul_comm _ _
    change (∏ i, compactTorusCharacter L (wilsonExteriorFourierModes k l i) ((e z) i)) *
      uvOrderedCumulant P (fun i ↦ F i (z i)) = _
    rw [hJ]
    exact (uvOrderedCumulant_mul_slots (fun i ↦ J i (z i)) (fun i ↦ F i (z i))).symm
  simp_rw [hY]
  rw [uvOrderedCumulant_integral_product (fun _ : V ↦ ν) X hInt,← uvOrderedCumulant_mul_slots]
  apply congrArg (uvOrderedCumulant P)
  funext i ω
  exact wilsonSmoothedOperatorEndpoint_prod_integral_fourier ht (U i ω) (k i) (l i)

def wilsonVertexOnGreen (K : Op) (G Q : ℂ[X]) (M n : ℕ) (A : C(T,ℂ)) : Op :=
  (finiteVertex (M+1) (uvBoundedPotential A G Q) (C K)).coeff n

theorem wilsonVertexOnGreen_envelope (K : Op) (G Q : ℂ[X]) {M n : ℕ} (hn : n ≤ M)
    (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A) :
    StronglyMeasurable (fun ω ↦ wilsonVertexOnGreen K G Q M n (A ω)) ∧
      ∃ (B : ℝ), 0 ≤ B ∧ ∃ d : ℕ, ∀ ω, ‖wilsonVertexOnGreen K G Q M n (A ω)‖ ≤ B * (1+‖A ω‖)^d := by
  have h := uvBoundedVertexCoefficient_local_envelope G Q M (fun _ ↦ K) (fun _ ↦ 0)
    (s := 0) (ε := 1) (k := ‖K‖ + 1) (h := 1)
    (le_add_of_nonneg_left (norm_nonneg _)) le_rfl (fun _ _ ↦ le_add_of_nonneg_right zero_le_one)
    (fun _ _ ↦ by simp)
  obtain ⟨B,hB,d,hBound⟩ := h.2
  exact ⟨(h.1 0 n).1.comp_stronglyMeasurable hA,B,zero_le_one.trans hB,d,fun ω ↦
    (hBound 0 (Metric.mem_ball_self zero_lt_one) (A ω) n hn).1⟩

theorem wilsonOperatorFourierObservation_envelope (K : Op) (G Q : ℂ[X]) {M n : ℕ} (hn : n ≤ M)
    (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A) (k l : Grid 4) :
    MomentEnveloped (fun ω ↦ 1+‖A ω‖)
      (fun ω ↦ wilsonOperatorFourierObservation (wilsonVertexOnGreen K G Q M n (A ω)) k l) := by
  let χ := taggedStochasticCharacter4 L (-k)
  let F : Op →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ (0 : T)).comp
    ((uvBoundedConvolution volume χ (taggedStochasticCharacter4_integrable L (-k))).comp
      (ContinuousLinearMap.apply ℂ C(T,ℂ) (taggedStochasticCharacter4 L l)))
  have hF (U : Op) : F U = wilsonOperatorFourierObservation U k l :=
    taggedStochasticCharacter4_convolution_at_zero L k _
  obtain ⟨hU,B,hB,d,hBound⟩ := wilsonVertexOnGreen_envelope K G Q hn A hA
  refine ⟨?_,‖F‖*B,by positivity,d,fun ω ↦ ?_⟩
  · simp_rw [← hF]
    exact (F.continuous.comp_stronglyMeasurable hU).measurable
  · change ‖wilsonOperatorFourierObservation (wilsonVertexOnGreen K G Q M n (A ω)) k l‖ ≤ _
    rw [← hF]
    exact ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBound ω) (norm_nonneg _))).trans_eq
      (mul_assoc _ _ _).symm

set_option maxHeartbeats 850000 in
theorem wilsonEndpointCumulantOnGreen_fourier_test (K : V → ℝ → Op)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {t : ℝ} (ht : 0 < t)
    (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P) (s : ℝ) (k l : V → Grid 4) :
    stationaryEndpointFourier (L := L) (wilsonExteriorFourierModes k l)
      (fun z ↦ wilsonEndpointCumulantOnGreen (P := P) K G Q M n ht A (s,z)) =
      (∏ i, wilsonExteriorHeatMultiplier L t (k i) * wilsonExteriorHeatMultiplier L t (l i)) *
        uvOrderedCumulant P (fun i ω ↦
          wilsonOperatorFourierObservation (wilsonVertexOnGreen (K i s) (G i) (Q i) (M i) (n i) (A ω)) (k i) (l i)) := by
  let U (i : V) (ω : Ω) := wilsonVertexOnGreen (K i s) (G i) (Q i) (M i) (n i) (A ω)
  have h (i : V) := wilsonVertexOnGreen_envelope (K i s) (G i) (Q i) (hn i) A hA
  choose c hc d hCost using fun i ↦ (h i).2
  let C₀ := 1 + ∑ i, c i
  let D := ∑ i, d i
  let B (ω : Ω) := C₀ * (1+‖A ω‖)^D
  have hC₀ : 0 ≤ C₀ := add_nonneg zero_le_one (sum_nonneg fun i _ ↦ hc i)
  have hB (ω : Ω) : 0 ≤ B ω := mul_nonneg hC₀ (by positivity)
  have hPow (j : ℕ) : Integrable (fun ω ↦ B ω^j) P := by
    simpa only [B,mul_pow,← pow_mul] using (hMom (D*j)).const_mul (C₀^j)
  have hBound (i : V) (ω : Ω) : ‖U i ω‖ ≤ B ω := by
    have hc' : c i ≤ C₀ := (Finset.single_le_sum (fun j _ ↦ hc j) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
    have hd' : d i ≤ D := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (mem_univ i)
    exact (hCost i ω).trans (mul_le_mul hc' (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hd')
      (by positivity) hC₀)
  exact wilsonStochasticOperatorEndpoints_fourier_test ht U (fun i ↦ (h i).1) B hB hPow hBound k l

end PAM4D
