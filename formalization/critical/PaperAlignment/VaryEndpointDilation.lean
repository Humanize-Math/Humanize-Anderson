import PaperAlignment.VaryEndpointRay
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Continuity of varying amplitudes for weak convergence, without
moment bounds. Dilation also commutes with the Borel realization in each
Sobolev order, including on the complementary set of the realization. -/
noncomputable section
namespace Critical.VaryEndpoint
open MeasureTheory Filter Topology BoundedContinuousFunction
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

theorem tendsto_dilate {μ : ℕ → Law} {ν : Law} {a : ℕ → ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => dilate (a n) (μ n)) atTop (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
  apply tendsto_integral_of_forall_integral_le_liminf_integral
  intro f hf
  apply integral_le_liminf_integral_of_forall_isOpen_measure_le_liminf_measure (f := f) hf
  intro G hG
  let U (n : ℕ) := interior {x : Fourier | ∀ k ≥ n, a k • x ∈ G}
  have hm : Monotone U := by
    intro n m hnm
    exact interior_mono fun x hx k hk => hx k (hnm.trans hk)
  have hc : G ⊆ ⋃ n, U n := by
    intro x hx
    have hh : Continuous (fun z : ℝ × Fourier => z.1 • z.2) := by fun_prop
    have hmem := (hh.tendsto (1,x)) (hG.mem_nhds (show (1:ℝ) • x ∈ G by simpa))
    rw [nhds_prod_eq] at hmem
    obtain ⟨B,hB,D,hD,he⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨n,hn⟩ := eventually_atTop.1 (ha.eventually hB)
    refine Set.mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset hD fun y hy k hk => he (show (a k,y) ∈ B ×ˢ D from ⟨hn k hk,hy⟩)
  refine (measure_mono hc).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun n => (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
    (show IsOpen (U n) from isOpen_interior)).trans ?_
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [dilate,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (show Continuous (fun y : Fourier => a k • y) by fun_prop).measurable
      hG.measurableSet]
  exact measure_mono fun x hx => (interior_subset hx) k hk

theorem raw_smul (a : ℝ) (x : Fourier) (k : Mode) : raw (a • x) k = a * raw x k := by
  rw [raw,raw,lp.coeFn_smul,Pi.smul_apply,Complex.real_smul,mul_div_assoc]

theorem order_smul {x : Fourier} {t : ℝ} (h : HasOrder t x) (a : ℝ) : HasOrder t (a • x) := by
  unfold HasOrder at *
  refine (h.mul_left (‖(a:ℂ)‖^2)).congr fun k => ?_
  rw [raw_smul,mul_left_comm (factor t k:ℂ),norm_mul (a:ℂ),mul_pow]

theorem orderSample_smul {a : ℝ} (ha : a ≠ 0) (t : ℝ) (x : Fourier) :
    orderSample t (a • x) = a • orderSample t x := by
  by_cases hx : HasOrder t x
  · ext k
    rw [orderSample_apply (order_smul hx a),lp.coeFn_smul,Pi.smul_apply,orderSample_apply hx,
      raw_smul,Complex.real_smul,mul_left_comm]
  · have hh : ¬ HasOrder t (a • x) := by
      intro h
      exact hx (by simpa only [inv_smul_smul₀ ha] using order_smul h a⁻¹)
    simp only [orderSample,dif_neg hx,dif_neg hh,smul_zero]

theorem orderLaw_dilate {a : ℝ} (ha : a ≠ 0) (t : ℝ) (μ : Law) :
    orderLaw t (dilate a μ) = dilate a (orderLaw t μ) := by
  have hc : Continuous (fun x : Fourier => a • x) := by fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  simp only [orderLaw,dilate,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (orderSample_measurable t) hc.measurable,
    Measure.map_map hc.measurable (orderSample_measurable t)]
  exact congrArg (fun f => (μ : Measure Fourier).map f) (funext (orderSample_smul ha t))

theorem to94_smul (a : ℝ) (x : Fourier) : to94 (a • x) = a • to94 x := by
  ext k
  simp only [to94,lp.coeFn_smul,Pi.smul_apply,lower_apply,Complex.real_smul,mul_left_comm]

theorem score_dilate {a : ℝ} (ha : |a| ≤ 2) (μ : Law) :
    score (dilate a μ) ≤ 2 * score μ := by
  have hc : Measurable (fun x : Fourier => a • x) := (by fun_prop : Continuous _).measurable
  have hi := detector_integrable (dilate a μ)
  rw [dilate,ProbabilityMeasure.toMeasure_map,integrable_map_measure
    detector_cont.measurable.aestronglyMeasurable hc.aemeasurable] at hi
  rw [score,dilate,ProbabilityMeasure.toMeasure_map,integral_map hc.aemeasurable
    detector_cont.measurable.aestronglyMeasurable,score,← integral_const_mul]
  refine integral_mono hi ((detector_integrable μ).const_mul _) fun x => ?_
  change detector (a • x) ≤ 2 * detector x
  rw [detector,detector,to94_smul,norm_smul,Real.norm_eq_abs,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right ha (norm_nonneg (to94 x))
  have hr := mul_nonneg (abs_nonneg a) (sq_nonneg ‖to94 x‖)
  linarith

end Critical.VaryEndpoint
