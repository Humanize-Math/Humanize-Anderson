import FixedMass.PhysicalNonlinearTensorSuffixTail
import FixedMass.PhysicalCoupledPoissonDecay
import FixedMass.NonlinearRelativeRemainderLimit

/-! At z = 1 the summed physical residual keeps the retained endpoint
term. The logarithmic number of stages changes neither its limiting
error nor the exponential rate of the excluded event. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1500000 in
theorem exists_physicalNonlinearTensor_selectedEnvelope
    {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L η q : I → ℝ) (N : I → ℕ) (hL : Tendsto L l atTop)
    (hq : Tendsto q l (𝓝[>] (0:ℝ)))
    {D C C' M₀ G J P : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hM₀ : 0 ≤ M₀)
    (hG : 0 ≤ G) (hPJ : P < J) (k : ℕ)
    (hN : ∀ᶠ i in l, ((N i : ℝ)+1) ≤ D*(1+Real.log (L i)))
    (X Y Z : ∀ i, Ω i → ℝ)
    (hSuffix : ∀ᶠ i in l, (μ i).real {ω |
        C*((N i:ℝ)+1)*(M₀*(1+Real.log (L i)))^4*(1/Real.sqrt (L i))*(1+Real.log (L i))^(2*k)+
          C*(η i)^2*(1+|Real.log (η i)|)^4 < |X i ω-Y i ω|} ≤
        ((N i:ℝ)+1)*(8*Real.exp (-(J*L i))))
    (hStart : ∀ᶠ i in l, (μ i).real {ω |
        C'*((1+|Real.log (q i)|)^4*(1/Real.sqrt (L i)+(q i)^2)+(q i)^3) < |Y i ω-Z i ω|} ≤
        G*Real.exp (-(J*L i)))
    (hStartLog : ∀ᶠ i in l, 1+|Real.log (q i)| ≤ M₀*(1+Real.log (L i))) :
    ∃ (e : I → ℝ) (J' : ℝ), P < J' ∧ Tendsto e l (𝓝 0) ∧
      ∀ᶠ i in l, μ i {ω | C*(η i)^2*(1+|Real.log (η i)|)^4+e i < |X i ω-Z i ω|} ≤
        ENNReal.ofReal (Real.exp (-(J'*L i))) := by
  let a (i : I) := 1+Real.log (L i)
  let e (i : I) := C*D*M₀^4*(a i)^(2*k+5)/Real.sqrt (L i)+
    C'*(M₀^4*(a i)^4/Real.sqrt (L i)+(q i)^2*(1+|Real.log (q i)|)^4+(q i)^3)
  let J' := (P+J)/2
  have hJ' : P < J' := by dsimp only [J']; linarith
  have hJ'' : J' < J := by dsimp only [J']; linarith
  have hCoarse (k : ℕ) : Tendsto (fun i ↦ (a i)^k/Real.sqrt (L i)) l (𝓝 0) := by
    refine ((tendsto_coarse_logPower_mul_rpow k (show (1:ℝ)/4 ≤ 1/2 by norm_num)).comp hL).congr' ?_
    filter_upwards [hL.eventually_ge_atTop (0:ℝ)] with i hi
    simp only [Function.comp_apply,a,Real.sqrt_eq_rpow,Real.rpow_neg (show 0 ≤ L i from hi),div_eq_mul_inv]
  have hq₀ := hq.mono_right nhdsWithin_le_nhds
  have hEdge := hq₀.mul ((tendsto_mul_nonlinear_small_log_power 4).comp hq)
  rw [mul_zero] at hEdge
  have hEdge' : Tendsto (fun i ↦ (q i)^2*(1+|Real.log (q i)|)^4) l (𝓝 0) := by
    exact hEdge.congr fun i ↦ by simp only [Function.comp_apply,pow_two,mul_assoc]
  have he : Tendsto e l (𝓝 0) := by
    have h₁ := (hCoarse (2*k+5)).const_mul (C*D*M₀^4)
    have h₂ := (((hCoarse 4).const_mul (M₀^4)).add hEdge').add (hq₀.pow 3)
    simpa only [e,mul_div_assoc,mul_zero,add_zero,zero_pow (by decide : (3:ℕ) ≠ 0)] using
      h₁.add (h₂.const_mul C')
  have hExp := hL.eventually (eventually_poly_mul_exp_neg_le_exp (C := 8*D+G) (p := 1) hJ'')
  refine ⟨e,J',hJ',he,?_⟩
  filter_upwards [hN,hSuffix,hStart,hStartLog,hExp,hL.eventually_ge_atTop (1:ℝ)] with i
    hiN hiS hiQ hiLog hiExp hiL
  have ha : 0 ≤ a i := add_nonneg zero_le_one (Real.log_nonneg hiL)
  have haL : a i ≤ L i := by
    have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hiL)
    dsimp only [a]
    linarith only [h]
  let E := Real.exp (-(J*L i))
  let B₁ := C*((N i:ℝ)+1)*(M₀*(a i))^4*(1/Real.sqrt (L i))*(a i)^(2*k)
  let B₂ := C'*((1+|Real.log (q i)|)^4*(1/Real.sqrt (L i)+(q i)^2)+(q i)^3)
  let B₃ := C*(η i)^2*(1+|Real.log (η i)|)^4
  have hB₁ : B₁ ≤ C*D*M₀^4*(a i)^(2*k+5)/Real.sqrt (L i) := by
    dsimp only [B₁]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hiN hC) (pow_nonneg (mul_nonneg hM₀ ha) _))
      (by positivity)) (pow_nonneg ha _)).trans_eq ?_
    rw [pow_add,mul_pow]
    ring
  have hB₂ : B₂ ≤ C'*(M₀^4*(a i)^4/Real.sqrt (L i)+(q i)^2*(1+|Real.log (q i)|)^4+(q i)^3) := by
    dsimp only [B₂]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|Real.log (q i)|) hiLog 4
    have hh := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1/Real.sqrt (L i))
    rw [mul_pow] at hh
    refine mul_le_mul_of_nonneg_left ?_ hC'
    rw [mul_add,mul_one_div,mul_comm ((1+|Real.log (q i)|)^4) ((q i)^2)]
    exact add_le_add_right (add_le_add_right (by simpa only [mul_one_div] using hh) _) _
  have hSubset : {ω | B₃+e i < |X i ω-Z i ω|} ⊆ {ω | B₁+B₃+B₂ < |X i ω-Z i ω|} := by
    intro p hp
    exact (show B₁+B₃+B₂ ≤ B₃+e i by dsimp only [e]; linarith only [hB₁,hB₂]).trans_lt hp
  have hSum := measureReal_abs_add_gt_le (μ := μ i) (fun p ↦ X i p-Y i p) (fun p ↦ Y i p-Z i p) (B₁+B₃) B₂
  simp only [sub_add_sub_cancel] at hSum
  have hReal := (measureReal_mono hSubset).trans (hSum.trans (add_le_add hiS hiQ))
  have hPBound : ((N i:ℝ)+1)*(8*E)+G*E ≤ (8*D+G)*(L i)^((1:ℝ))*E := by
    have hLinear : ((N i:ℝ)+1) ≤ D*(L i) := hiN.trans (mul_le_mul_of_nonneg_left haL hD)
    refine (add_le_add_right (mul_le_mul_of_nonneg_right hLinear (by dsimp only [E]; positivity)) _).trans ?_
    rw [Real.rpow_one,add_mul,add_mul]
    have hG' := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hG hiL) (show 0 ≤ E from Real.exp_nonneg _)
    linarith only [hG',show D*L i*(8*E) = 8*D*L i*E by ring]
  have hReal' := hReal.trans (hPBound.trans hiExp)
  have hENN := ENNReal.ofReal_le_ofReal hReal'
  rwa [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top (μ i) _)] at hENN

end FixedMass
