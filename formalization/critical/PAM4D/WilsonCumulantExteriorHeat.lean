import PAM4D.WilsonOperatorExteriorHeat
import PAM4D.StochasticProductCumulant
import PAM4D.WilsonClosedClock

/-!
# Exact all-slot exterior heat transport for actual stochastic operators
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T,ℂ) →L[ℂ] C(T,ℂ)

def wilsonStochasticOperatorEndpoints {b : ℝ} (hb : 0 < b) (U : V → Ω → Op)
    (z : V × Bool → T) : ℂ :=
  uvOrderedCumulant P (fun i ω ↦ uvBoundedComplexHeatConvolution L (b:ℂ) hb
    (U i ω (uvArityRightHeatProfile4 hb (z (i,true)))) (z (i,false)))

set_option maxHeartbeats 1300000 in
theorem wilsonStochasticOperatorEndpoints_heatTransport {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (U : V → Ω → Op) (hU : ∀ i, StronglyMeasurable (U i))
    (B : Ω → ℝ) (hB : ∀ ω, 0 ≤ B ω) (hPow : ∀ n : ℕ, Integrable (fun ω ↦ B ω^n) P)
    (hBound : ∀ i ω, ‖U i ω‖ ≤ B ω) (x : V × Bool → T) :
    wilsonExteriorHeatTransport a (wilsonStochasticOperatorEndpoints (P := P) hb U) x =
      wilsonStochasticOperatorEndpoints (P := P) (add_pos ha hb) U x := by
  let e := wilsonExteriorPairing (V := V) (X := T)
  let S := uvBoundedComplexHeatConvolution L (b:ℂ) hb
  let f := uvArityRightHeatProfile4 (L := L) hb
  let g (i : V) (r : Bool) (z : T) : ℂ := compactTorusHeat4 L a (x (i,r)-z)
  let F (i : V) (z : T × T) (ω : Ω) : ℂ := S (U i ω (f z.2)) z.1
  let J (i : V) (z : T × T) := g i false z.1 * g i true z.2
  let X (i : V) (z : T × T) (ω : Ω) := J i z * F i z ω
  let ν : Measure (T × T) := volume.prod volume
  have hg (i : V) (r : Bool) : Continuous (g i r) := Complex.continuous_ofReal.comp
    ((uvCompactTorusHeat4_continuous ha).comp (continuous_const.sub continuous_id))
  have hJ (i : V) : Continuous (J i) := ((hg i false).comp continuous_fst).mul ((hg i true).comp continuous_snd)
  have hf : Continuous f := wilsonEndpointRightHeat_continuous hb
  obtain ⟨R,hR⟩ := (isCompact_univ (X := T)).exists_bound_of_continuousOn hf.continuousOn
  let R₀ := max R 0
  have hR₀ (z : T) : ‖f z‖ ≤ R₀ := (hR z (Set.mem_univ _)).trans (le_max_left _ _)
  let c (i : V) := ‖(⟨J i,hJ i⟩ : C(T × T,ℂ))‖ * ‖S‖ * R₀
  have hc (i : V) : 0 ≤ c i := by dsimp [c,R₀]; positivity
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
    exact ((hJ i).measurable.comp measurable_fst).mul hW
  have hXB (i : V) (z : T × T) (ω : Ω) : ‖X i z ω‖ ≤ c i * B ω := by
    have hEval (T₀ : Op) (v : C(T,ℂ)) (z : T) : ‖T₀ v z‖ ≤ ‖T₀‖ * ‖v‖ :=
      ((T₀ v).norm_coe_le_norm z).trans (T₀.le_opNorm v)
    rw [show ‖X i z ω‖ = ‖J i z‖ * ‖S (U i ω (f z.2)) z.1‖ from norm_mul _ _]
    calc
      _ ≤ ‖(⟨J i,hJ i⟩ : C(T × T,ℂ))‖ * (‖S‖ * (B ω * R₀)) :=
        mul_le_mul ((⟨J i,hJ i⟩ : C(T × T,ℂ)).norm_coe_le_norm z)
          ((hEval S _ _).trans (mul_le_mul_of_nonneg_left
            ((U i ω).le_opNorm _ |>.trans (mul_le_mul (hBound i ω) (hR₀ _) (norm_nonneg _) (hB ω)))
            (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by dsimp [c]; ring
  letI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hInt (p : Setoid V) (z : Quotient p) : Integrable
      (fun q : (UVDependentBlock p z → T × T) × Ω ↦ ∏ i : UVDependentBlock p z, X i.1 (q.1 i) q.2)
      ((Measure.pi (fun _ : UVDependentBlock p z ↦ ν)).prod P) := by
    exact integrable_product_under_power_envelope (fun _ : UVDependentBlock p z ↦ ν)
      (fun i ↦ X i.1) (fun i ↦ hX i.1) B hPow (fun i ↦ c i.1) (fun _ ↦ 1)
      (fun i q ω ↦ by simpa only [pow_one] using hXB i.1 q ω)
  have he (z : V → T × T) : wilsonExteriorHeatKernel a x (e z) = ∏ i, J i (z i) := by
    unfold wilsonExteriorHeatKernel
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_bool]
    exact mul_comm (g i true (z i).2) (g i false (z i).1)
  have hF (z : V → T × T) :
      wilsonStochasticOperatorEndpoints (P := P) hb U (e z) = uvOrderedCumulant P (fun i ↦ F i (z i)) := rfl
  let F₀ (z : V × Bool → T) := wilsonExteriorHeatKernel a x z * wilsonStochasticOperatorEndpoints (P := P) hb U z
  have hReindex : (∫ z : V → T × T, F₀ (e z)) = wilsonExteriorHeatTransport a
      (wilsonStochasticOperatorEndpoints (P := P) hb U) x :=
    (wilsonExteriorPairing_volume_preserving (V := V) (X := T)).integral_comp' F₀
  have hPoint (z : V → T × T) : F₀ (e z) = uvOrderedCumulant P (fun i ↦ X i (z i)) := by
    change wilsonExteriorHeatKernel a x (e z) * wilsonStochasticOperatorEndpoints (P := P) hb U (e z) = _
    rw [he,hF]
    exact (uvOrderedCumulant_mul_slots (fun i ↦ J i (z i)) (fun i ↦ F i (z i))).symm
  have hReindex' : wilsonExteriorHeatTransport a (wilsonStochasticOperatorEndpoints (P := P) hb U) x =
      ∫ z, uvOrderedCumulant P (fun i ↦ X i (z i)) ∂Measure.pi (fun _ : V ↦ ν) := by
    rw [← hReindex,volume_pi]
    exact integral_congr_ae (.of_forall hPoint)
  rw [hReindex']
  rw [uvOrderedCumulant_integral_product (fun _ : V ↦ ν) X hInt]
  unfold wilsonStochasticOperatorEndpoints
  apply congrArg (uvOrderedCumulant P)
  funext i ω
  exact wilsonSmoothedOperatorEndpoint_prod_integral_heat ha hb (U i ω) (x (i,false)) (x (i,true))

set_option maxHeartbeats 850000 in
theorem wilsonEndpointCumulantOnGreen_heatTransport {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (K : V → ℝ → Op) (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i)
    (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P) (t : ℝ) (x : V × Bool → T) :
    wilsonExteriorHeatTransport a (fun z ↦ wilsonEndpointCumulantOnGreen (P := P) K G Q M n hb A (t,z)) x =
      wilsonEndpointCumulantOnGreen (P := P) K G Q M n (add_pos ha hb) A (t,x) := by
  let U (i : V) (ω : Ω) :=
    (finiteVertex (M i+1) (uvBoundedPotential (A ω) (G i) (Q i)) (C (K i t))).coeff (n i)
  have hEnv (i : V) := uvBoundedVertexCoefficient_local_envelope (G i) (Q i) (M i) (fun _ ↦ K i t)
    (fun _ ↦ 0) (s := 0) (ε := 1) (k := ‖K i t‖ + 1) (h := 1)
    (le_add_of_nonneg_left (norm_nonneg _)) le_rfl (fun _ _ ↦ le_add_of_nonneg_right zero_le_one)
    (fun _ _ ↦ by simp)
  choose c hc d hCost using fun i ↦ (hEnv i).2
  let C₀ := 1 + ∑ i, c i
  let D := ∑ i, d i
  let B (ω : Ω) := C₀ * (1+‖A ω‖)^D
  have hC₀ : 0 ≤ C₀ := add_nonneg zero_le_one (sum_nonneg fun i _ ↦ zero_le_one.trans (hc i))
  have hB (ω : Ω) : 0 ≤ B ω := mul_nonneg hC₀ (by positivity)
  have hPow (n : ℕ) : Integrable (fun ω ↦ B ω^n) P := by
    simpa only [B,mul_pow,← pow_mul] using (hMom (D*n)).const_mul (C₀ ^ n)
  have hU (i : V) : StronglyMeasurable (U i) :=
    ((hEnv i).1 0 (n i)).1.comp_stronglyMeasurable hA
  have hBound (i : V) (ω : Ω) : ‖U i ω‖ ≤ B ω := by
    have hQ : ‖U i ω‖ ≤ c i * (1+‖A ω‖)^d i :=
      (hCost i 0 (Metric.mem_ball_self zero_lt_one) (A ω) (n i) (hn i)).1
    have hc' : c i ≤ C₀ :=
      (Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hc j)) (mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have hd' : d i ≤ D := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (mem_univ i)
    exact hQ.trans (mul_le_mul hc' (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hd')
      (by positivity) hC₀)
  exact wilsonStochasticOperatorEndpoints_heatTransport ha hb U hU B hB hPow hBound x

end PAM4D
