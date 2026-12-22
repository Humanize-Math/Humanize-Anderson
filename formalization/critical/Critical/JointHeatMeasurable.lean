import Critical.JointHeatFourth
import PAM4D.BoundedKernelHilbertSchmidt

/-! The fourth moment after smoothing is a continuous functional
of an L² input at every positive smoothing time. This avoids any
assumption about jointly measurable representatives of the inverse. -/
noncomputable section
namespace Critical.Screen.CutHeat
open PAM4D FixedMass MeasureTheory Shield.Method Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

private theorem row_functional {K : UnitTorus × UnitTorus → ℂ} {B : ℝ} (hK : Measurable K)
    (hb : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B) (x : UnitTorus) :
    ∃ u : UnitTorusL2, ‖u‖ ≤ B ∧ ∀ f : UnitTorusL2,
      boundedIntegralKernelFn volume K f x = ⟪u,f⟫_ℂ := by
  let g (y : UnitTorus) := conj (K (x,y))
  have hg : MemLp g 2 volume := by
    have hm : Measurable g := Complex.continuous_conj.measurable.comp
      (hK.comp (measurable_const.prodMk measurable_id))
    exact MemLp.of_bound hm.aestronglyMeasurable B
      (.of_forall fun y => by rw [show g y = conj (K (x,y)) from rfl,Complex.norm_conj]; exact hB _)
  let u := hg.toLp g
  have he : ∀ᵐ y ∂volume, u y = conj (K (x,y)) := hg.coeFn_toLp
  refine ⟨u,?_,fun f => ?_⟩
  · have hh : ‖u‖^2 ≤ B^2 := by
      rw [← complexL2_integral_norm_sq]
      refine (integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _) (integrable_const
        (μ := (volume : Measure UnitTorus)) (B^2)) ?_).trans_eq (by simp)
      filter_upwards [he] with y hy
      rw [hy,Complex.norm_conj]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB _) _
    nlinarith only [hh,hb]
  · rw [boundedIntegralKernelFn,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [RCLike.inner_apply',hy]
    simp

theorem continuous_fourth {σ : ℝ} {χ : UnitTorus × UnitTorus → ℝ}
    (hs : 0 < σ) (hm : Measurable χ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1) :
    Continuous (fun f => fourth (operator hs hm hc f)) := by
  let K := kernel σ χ
  let B := (torusHeatKernel_bounded (L := 1) hs).choose
  have hb : 0 ≤ B := (torusHeatKernel_bounded (L := 1) hs).choose_spec.1
  have hB : ∀ z, ‖K z‖ ≤ B := fun z => (kernel_norm_le σ hc z).trans
    ((torusHeatKernel_bounded (L := 1) hs).choose_spec.2 z)
  have hk : Measurable K := kernel_measurable σ hm
  let F (f : UnitTorusL2) (x : UnitTorus) := ‖boundedIntegralKernelFn volume K f x‖^4
  have he (f : UnitTorusL2) : fourth (operator hs hm hc f) = ∫ x : UnitTorus, F f x := by
    apply integral_congr_ae
    filter_upwards [boundedIntegralKernelOperator_coe hk hb hB f] with x hx
    exact congrArg (fun z : ℂ => ‖z‖^4) hx
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro f
  refine tendsto_integral_filter_of_dominated_convergence (F := F)
    (fun _ => (B*(‖f‖+1))^4) (.of_forall fun g =>
      ((boundedIntegralKernelFn_measurable hk g).norm.pow_const 4).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [continuousAt_id.norm.eventually
      (ge_mem_nhds (show ‖f‖ < ‖f‖+1 by linarith))] with g hg
    refine .of_forall fun x => ?_
    obtain ⟨u,hu,hu'⟩ := row_functional hk hb hB x
    dsimp only [F]
    rw [Real.norm_of_nonneg (by positivity),hu']
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_inner_le_norm _ _).trans (mul_le_mul hu hg (norm_nonneg _) hb)) 4
  · refine .of_forall fun x => ?_
    obtain ⟨u,_,hu⟩ := row_functional hk hb hB x
    simp_rw [F,hu]
    exact ((innerSL ℂ u).continuous.norm.pow 4).continuousAt

end Critical.Screen.CutHeat
