import PaperAlignment.NativeDual

/-! No loss of information in the strong distribution space. -/
noncomputable section
namespace Critical.Native
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 3200000

def testMode (i : RealTorusMode) : UnitTorusNativeTestSpace :=
  NativePeriodicTest.mk
    ⟨fun x => (realTorusModeFn i x : ℂ), Complex.continuous_ofReal.comp
      (continuous_realTorusModeFn i)⟩
    (fun _ => rfl) (Complex.ofRealCLM.contDiff.comp (contDiff_realTorusModeFn_lift i))

theorem vector_mode (i : RealTorusMode) : vector (testMode i) = complexRealTorusMode i := by
  apply Lp.ext
  have hh : ⇑(vector (testMode i)) =ᵐ[(volume : Measure UnitTorus)] ⇑(testMode i).value :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (volume : Measure UnitTorus) (testMode i).value
  exact hh.trans (complexRealTorusMode_coe i).symm

def testEntry (d : Space) (i j : RealTorusMode) : ℝ :=
  d (tensor (testMode i) (testMode j))

theorem testEntry_embed (i j : RealTorusMode) (x : Fourier) :
    testEntry (embed x) i j = coords x (i,j) := by
  have h : Continuous (fun y : Fourier => testEntry (embed y) i j) :=
    (continuous_eval_const _).comp embed_cont
  have h' : Continuous (fun y : Fourier => coords y (i,j)) :=
    (continuous_pi_iff.mp coords_cont) (i,j)
  refine congrFun (dense_operators.equalizer h h' ?_) x
  funext A
  simp only [Function.comp_apply,testEntry,tensor_eval,vector_mode,coords_kernel,unitTorusOperatorPair]

/-- Matrix coefficient, with frequency pair (k,−l) in the distribution convention. -/
def matrix (d : Space) (k l : Grid 4) : ℂ :=
  ⟨testEntry d (k,false) (l,false) + testEntry d (k,true) (l,true),
    testEntry d (k,false) (l,true) - testEntry d (k,true) (l,false)⟩

theorem matrix_embed {x : Fourier} (hx : RealSymmetric x) (k l : Grid 4) :
    matrix (embed x) k l = raw x (k,l) := by
  have e₁ := (hx.raw_eq k l).1
  have e₂ := (hx.raw_eq k l).2
  have e₃ := (hx.raw_eq k (-l)).1
  rw [neg_neg] at e₃
  have e₄ := (hx.raw_eq l k).1
  have e₅ := hx.kernel_swap l k
  have e₆ := (hx.raw_eq l (-k)).1
  rw [neg_neg] at e₆
  simp only [matrix, testEntry_embed, coords, entry, e₁,e₂,e₃,e₄,e₅,e₆]
  apply Complex.ext <;> simp [pos,neg,Complex.mul_re,Complex.mul_im] <;> ring

theorem injective : Set.InjOn embed {x | RealSymmetric x} := by
  intro x hx y hy he
  ext k
  have eq := (matrix_embed hx k.1 k.2).symm.trans
    ((congrArg (fun d => matrix d k.1 k.2) he).trans (matrix_embed hy k.1 k.2))
  have hp := Complex.ofReal_ne_zero.mpr (factor_pos 16 k).ne'
  unfold raw at eq
  exact mul_right_cancel₀ (inv_ne_zero hp) (by simpa only [div_eq_mul_inv] using eq)

variable (φ : UnitTorusMollifier) {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem full_inverse (i : Cutoff) (c : ℝ) :
    ∀ᵐ sample ∂(P : Measure Ω), ∀ k l : Grid 4,
      matrix (embed (kernel φ W i c sample)) k l =
        torusOperatorKernelCoeff (inverse φ W i c sample) k l := by
  have hs := physical_real_symmetric φ W i c
  rw [physicalLaw, ProbabilityMeasure.toMeasure_map] at hs
  filter_upwards [ae_of_ae_map (kernel_measurable φ W i c).aemeasurable hs] with sample hsample
  intro k l
  exact (matrix_embed hsample k l).trans (raw_kernel _ k l)

end Critical.Native
