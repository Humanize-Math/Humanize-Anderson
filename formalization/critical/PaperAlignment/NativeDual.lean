import PaperAlignment.NativeBasis
import PaperAlignment.SmoothReal

noncomputable section
namespace Critical.Native
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff NNReal ENNReal
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

def tensor (F G : UnitTorusNativeTestSpace) : UnitTorusNativeKernelTestSpace :=
  NativePeriodicTest.mk (unitNativeTensor F.value G.value)
    (fun p => by simp [unitNativeTensor, Complex.mul_im, F.im_zero, G.im_zero])
    (contDiff_unitNativeTensor _ _ F.smooth G.smooth)

def vector (F : UnitTorusNativeTestSpace) : UnitTorusL2 := torusInitialDataL2 F.value

theorem smooth_test {f : UnitTorusL2} (hf : SmoothReal f) :
    ∃ F : UnitTorusNativeTestSpace, vector F = f := by
  obtain ⟨g,hg,he⟩ := hf.exists_representative
  let G : C(UnitTorus, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  let F : UnitTorusNativeTestSpace :=
    NativePeriodicTest.mk G (fun _ => rfl) (Complex.ofRealCLM.contDiff.comp hg)
  refine ⟨F,Lp.ext ?_⟩
  have hh : ⇑(vector F) =ᵐ[(volume : Measure UnitTorus)] G :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (volume : Measure UnitTorus) G
  filter_upwards [hh,he] with x hx hy
  exact hx.trans hy.symm

theorem tensor_eval (A : UnitTorusOperator) (F G : UnitTorusNativeTestSpace) :
    embed (kernel16 A) (tensor F G) =
      ((⟪vector F, A (vector G)⟫_ℂ).re + (⟪vector G, A (vector F)⟫_ℂ).re) / 2 := by
  rw [embed_kernel,unitTorusNativeStrongKernel_apply]
  change (unitTorusOperatorDistribution A).1.pair (unitNativeProductTest
    (unitNativeTensor F.value G.value) (contDiff_unitNativeTensor _ _ F.smooth G.smooth)) = _
  rw [unitNativeProductTest_tensor _ _ F.smooth G.smooth F.im_zero G.im_zero]
  exact unitTorusOperatorDistribution_pair_nativeTensor _ _ _ F.smooth G.smooth F.im_zero G.im_zero

private def rankOne (k : Mode) (z : ℂ) : UnitTorusOperator :=
  (innerSL ℂ (torusOperatorMode 1 k.2)).smulRight (z • torusOperatorMode 1 k.1)

private theorem rankOne_eq (x : Fourier) (k : Mode) :
    kernel16 (rankOne k (raw x k)) = lp.single 2 k (x k) := by
  ext j
  have h := orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1)
  rw [kernel16_apply, torusOperatorKernelCoeff, rankOne, ContinuousLinearMap.smulRight_apply,
    innerSL_apply, inner_smul_right, inner_smul_right, h, h]
  by_cases hj : j = k
  · subst j
    rw [lp.single_apply_self, if_pos rfl, if_pos rfl, mul_one, one_mul, raw,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne')]
  rw [lp.single_apply_ne _ _ _ hj]
  by_cases hr : k.2 = j.2
  · have hl : k.1 ≠ j.1 := fun hh => hj (Prod.ext hh.symm hr.symm)
    simp [hr,hl,Ne.symm hl]
  · simp [hr,Ne.symm hr]

theorem dense_operators : DenseRange (kernel16 : UnitTorusOperator → Fourier) := by
  intro x
  have hs := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  refine mem_closure_of_tendsto hs (Eventually.of_forall ?_)
  intro s
  change (∑ k ∈ s, lp.single 2 k (x k)) ∈ Set.range kernel16
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    ext j
    simp [kernel16_apply, torusOperatorKernelCoeff]
  | @insert k s hk ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨rankOne k (raw x k) + A, ?_⟩
    rw [Finset.sum_insert hk, ← hA, ← rankOne_eq]
    ext j
    simp [kernel16_apply, torusOperatorKernelCoeff, inner_add_right, mul_add]

theorem tensor_eq {f : UnitTorusL2} (L : Fourier →L[ℝ] ℝ)
    (hL : ∀ A : UnitTorusOperator, L (kernel16 A) = (⟪f,A f⟫_ℂ).re)
    (F : UnitTorusNativeTestSpace) (hF : vector F = f) (x : Fourier) :
    embed x (tensor F F) = L x := by
  have h : Continuous (fun y : Fourier => embed y (tensor F F)) :=
    (continuous_eval_const _).comp embed_cont
  refine congrFun (dense_operators.equalizer h L.continuous ?_) x
  funext A
  simp only [Function.comp_apply,tensor_eval,hF,hL]
  ring

def push (μ : Law) : ProbabilityMeasure Space := μ.map embed_cont.measurable.aemeasurable

theorem push_cont : Continuous push := ProbabilityMeasure.continuous_map embed_cont

/-- A single genuine smooth real tensor excludes Gaussianity, including Dirac laws. -/
def NonGaussian (μ : ProbabilityMeasure Space) : Prop :=
  ∃ F : UnitTorusNativeTestSpace, ∀ (m : ℝ) (v : ℝ≥0),
    (μ : Measure Space).map (fun d => d (tensor F F)) ≠ gaussianReal m v

theorem nonGaussian {μ : Law} (h : QuadraticNonGaussian μ) : NonGaussian (push μ) := by
  obtain ⟨f,L,hf,hL,hne⟩ := h
  obtain ⟨F,hF⟩ := smooth_test hf
  refine ⟨F,fun m v => ?_⟩
  have hc : Continuous (fun d : Space => d (tensor F F)) := continuous_eval_const _
  rw [push,ProbabilityMeasure.toMeasure_map,Measure.map_map hc.measurable embed_cont.measurable]
  have he : (fun d : Space => d (tensor F F)) ∘ embed = L := funext (tensor_eq L hL F hF)
  rw [he]
  exact hne _ _

theorem nonconstant {μ : ProbabilityMeasure Space} (h : NonGaussian μ) (d : Space) :
    (μ : Measure Space) ≠ Measure.dirac d := by
  obtain ⟨F,hF⟩ := h
  intro e
  apply hF (d (tensor F F)) 0
  have hc : Continuous (fun a : Space => a (tensor F F)) := continuous_eval_const _
  rw [e,Measure.map_dirac hc.measurable, gaussianReal_zero_var]

variable (φ : UnitTorusMollifier) {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem of_window (h : Theorem11 φ W 0) :
    ∃ μ : ProbabilityMeasure Space,
      Tendsto (push ∘ actual φ W ∘ centeredCutoff φ W) (𝓝[>] 0) (𝓝 μ) ∧
        NonGaussian μ ∧ ∀ d, (μ : Measure Space) ≠ Measure.dirac d := by
  obtain ⟨ν,hν,hng,_⟩ := h.corollary
  have hn := nonGaussian hng
  exact ⟨push ν, (push_cont.tendsto ν).comp hν, hn, nonconstant hn⟩

end Critical.Native
