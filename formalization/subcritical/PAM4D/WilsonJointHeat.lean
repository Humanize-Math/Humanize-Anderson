import PAM4D.WilsonMovingEndpointHeat

/-!
# Joint positive-time continuity of the actual exterior heat profiles
-/

open Function MeasureTheory Set
open scoped ContinuousMap Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

local instance wilsonJointHaarNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

theorem wilsonRealHeatConvolution_eq_connector {s : ℝ} (hs : 0 < s) :
    uvBoundedComplexHeatConvolution L (s : ℂ) hs =
      angledConvolutionConnector4 L (u := 1) (by simp) (by norm_num) 0 s := by
  ext f x
  change (∫ y : T, compactTorusComplexHeat4 L (s : ℂ) y * f (x - y)) =
    ∫ y : T, angledHeatPathIntegrand4 L 1 0 s y * f (x - y)
  simp [angledHeatPathIntegrand4, angledTorusHeat4, hs]

theorem wilsonRealHeatConvolution_rightProfile {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : T) :
    uvBoundedComplexHeatConvolution L (a : ℂ) ha (uvArityRightHeatProfile4 hb y) =
      uvArityRightHeatProfile4 (add_pos ha hb) y := by
  ext x
  rw [uvBoundedComplexHeatConvolution_real_time ha]
  change uvConvolution volume (fun z : T ↦ (compactTorusHeat4 L a z : ℂ))
    (wilsonEndpointHeatProfile_integrable ha) (uvArityRightHeatProfile4 hb y) x = _
  rw [uvConvolution_kernel_form]
  change (∫ z : T, (compactTorusHeat4 L a (x - z) : ℂ) * (compactTorusHeat4 L b (y - z) : ℂ)) =
    (compactTorusHeat4 L (a + b) (y - x) : ℂ)
  have h₀ (z : T) : compactTorusHeat4 L b (y - z) = compactTorusHeat4 L b (z - y) := by
    rw [← compactTorusHeat4_neg L b (z - y), neg_sub]
  have h₁ : compactTorusHeat4 L (a+b) (y - x) = compactTorusHeat4 L (a+b) (x - y) := by
    rw [← compactTorusHeat4_neg L (a+b) (x - y), neg_sub]
  simp_rw [h₀, h₁, ← Complex.ofReal_mul, integral_complex_ofReal, compactTorusHeat4_semigroup L ha hb]

set_option maxHeartbeats 650000 in
theorem wilsonRightHeatProfile_continuousWithin {S : Type*} [TopologicalSpace S] {U : Set S}
    {a : S → ℝ} {y : S → T} (ha : ContinuousOn a U) (hy : ContinuousOn y U) (ha₀ : ∀ q ∈ U, 0 < a q) :
    ContinuousOn (fun q ↦ if h : 0 < a q then uvArityRightHeatProfile4 h (y q) else 0) U := by
  intro q hq
  let b := a q / 2
  have hb : 0 < b := half_pos (ha₀ q hq)
  have hqa : 0 < a q - b := by dsimp [b]; linarith [ha₀ q hq]
  let K (s : ℝ) := angledConvolutionConnector4 L (u := 1) (by simp) (by norm_num) 0 s
  have haC : ContinuousWithinAt (fun v : S ↦ a v - b) U q := (ha q hq).sub continuousWithinAt_const
  have hK₀ : ContinuousAt K (a q - b) :=
    angledConvolutionConnector4_continuousAt L (u := 1) (by simp) (by norm_num) 0 hqa
  have hKC : ContinuousWithinAt (fun v ↦ K (a v - b)) U q :=
    ContinuousAt.comp_continuousWithinAt (f := fun v : S ↦ a v - b) (x := q) hK₀ haC
  have hyC : ContinuousWithinAt (fun v ↦ uvArityRightHeatProfile4 hb (y v)) U q :=
    (wilsonEndpointRightHeat_continuous hb).continuousAt.comp_continuousWithinAt (hy q hq)
  have hEval : Continuous (fun p : (C(T, ℂ) →L[ℂ] C(T, ℂ)) × C(T, ℂ) ↦ p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hCont := hEval.continuousAt.comp_continuousWithinAt (hKC.prodMk hyC)
  have hNear : ∀ᶠ v in 𝓝[U] q, 0 < a v - b :=
    haC.tendsto.eventually (Ioi_mem_nhds hqa)
  have hEq {v : S} (hv : 0 < a v - b) : K (a v - b) (uvArityRightHeatProfile4 hb (y v)) =
      (if h : 0 < a v then uvArityRightHeatProfile4 h (y v) else 0) := by
    have hv₀ := (sub_add_cancel (a v) b) ▸ add_pos hv hb
    rw [dif_pos hv₀]
    change angledConvolutionConnector4 L (u := 1) (by simp) (by norm_num) 0 (a v - b)
      (uvArityRightHeatProfile4 hb (y v)) = _
    rw [← wilsonRealHeatConvolution_eq_connector hv, wilsonRealHeatConvolution_rightProfile hv hb]
    congr 1
    exact sub_add_cancel _ _
  exact hCont.congr_of_eventuallyEq (hNear.mono fun _ hv ↦ (hEq hv).symm) (hEq hqa).symm

theorem wilsonCompactTorusHeat4_joint_continuousOn :
    ContinuousOn (fun q : ℝ × T ↦ compactTorusHeat4 L q.1 q.2) (Ioi 0 ×ˢ univ) := by
  let U : Set (ℝ × T) := Ioi 0 ×ˢ univ
  have h := wilsonRightHeatProfile_continuousWithin (L := L) (U := U) continuous_fst.continuousOn
    (continuous_snd : Continuous (Prod.snd : ℝ × T → T)).continuousOn (fun q hq ↦ hq.1)
  have hEval : ContinuousOn (fun q : ℝ × T ↦ (if h : 0 < q.1 then uvArityRightHeatProfile4 h q.2 else 0) 0) U :=
    (continuous_eval_const (F := C(T, ℂ)) 0).comp_continuousOn h
  refine (Complex.continuous_re.comp_continuousOn hEval).congr ?_
  intro q hq
  change compactTorusHeat4 L q.1 q.2 = ((if h : 0 < q.1 then uvArityRightHeatProfile4 h q.2 else 0) 0).re
  rw [dif_pos (show 0 < q.1 from hq.1)]
  change compactTorusHeat4 L q.1 q.2 = ((compactTorusHeat4 L q.1 (q.2 - 0) : ℝ) : ℂ).re
  simp

end PAM4D
