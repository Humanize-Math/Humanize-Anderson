import Critical.StayGreen
import Critical.StayWaves

/-!
# First contact on an actual random elliptic sample

The mean is integrated after applying the scaled potential to each
fixed vector. This avoids operator-norm measurability on a nonseparable
space. The second application of the short Green operator follows the
subtraction of the actual mean of the first quadratic entry.
-/
noncomputable section
namespace Critical.Stay
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω) (d : Modes.Sample Ω)
  (S g : ℝ)

def potential (x : Ω) : UnitTorusOperator := (-(S:ℂ)) • d.V x

theorem potential_meas (u : UnitTorusL2) :
    Measurable (fun x => potential d S x u) := by
  simp only [potential,ContinuousLinearMap.smul_apply]
  exact measurable_const.smul (d.meas u)

private theorem measured_action (A : Ω → UnitTorusOperator)
    (ha : ∀ u, Measurable (fun x => A x u)) {f : Ω → UnitTorusL2} (hf : Measurable f) :
    Measurable (fun x => A x (f x)) := by
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun v x => A x v) (fun x => (A x).continuous) ha
  exact hm.comp (hf.prodMk measurable_id)

structure Source where
  G : KineticMatrix
  cube : matrixCube G (1/8)
  principal : d.ref.D = (matrixHeat G cube).D
  square : Integrable (fun x => ‖potential d S x‖^2) (Q : Measure Ω)

namespace Source
variable {Q d S} (b : Source Q d S)

include b in
theorem integrable_norm : Integrable (fun x => ‖potential d S x‖) (Q : Measure Ω) := by
  have hm := Readout.RandomPrincipal.measurable_norm (potential d S) (potential_meas d S)
  refine ((integrable_const (1:ℝ)).add b.square).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  change _ ≤ 1 + ‖potential d S x‖^2
  nlinarith only [sq_nonneg (1-‖potential d S x‖),sq_nonneg ‖potential d S x‖]

include b in
theorem integrable_apply (u : UnitTorusL2) :
    Integrable (fun x => potential d S x u) (Q : Measure Ω) :=
  (b.integrable_norm.mul_const ‖u‖).mono' (potential_meas d S u).aestronglyMeasurable
    (.of_forall fun x => (potential d S x).le_opNorm u)

private def meanLinear : UnitTorusL2 →ₗ[ℂ] UnitTorusL2 where
  toFun u := ∫ x, potential d S x u ∂(Q : Measure Ω)
  map_add' u v := by
    simp only [map_add,integral_add (b.integrable_apply u) (b.integrable_apply v)]
  map_smul' c u := by simp only [map_smul,integral_smul,RingHom.id_apply]

def M : UnitTorusOperator :=
  b.meanLinear.mkContinuous (∫ x, ‖potential d S x‖ ∂(Q : Measure Ω)) fun u => by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    exact integral_mono (b.integrable_apply u).norm (b.integrable_norm.mul_const ‖u‖)
      (fun x => (potential d S x).le_opNorm u)

theorem M_apply (u : UnitTorusL2) :
    b.M u = ∫ x, potential d S x u ∂(Q : Measure Ω) := rfl

def W (x : Ω) : UnitTorusOperator := potential d S x - b.M

theorem centered (u : UnitTorusL2) :
    (∫ x, b.W x u ∂(Q : Measure Ω)) = 0 := by
  simp only [W,ContinuousLinearMap.sub_apply,integral_sub (b.integrable_apply u)
    (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,M_apply,sub_self]

theorem W_apply {f : Ω → UnitTorusL2} (hf : Measurable f) :
    Measurable (fun x => b.W x (f x)) := by
  refine measured_action b.W (fun u => ?_) hf
  simp only [W,ContinuousLinearMap.sub_apply]
  exact (potential_meas d S u).sub measurable_const

def μ (k : Grid 4) : ℝ := (⟪torusOperatorMode 1 k,b.M (torusOperatorMode 1 k)⟫_ℂ).re

theorem M_real (u : UnitTorusL2) : conj ⟪u,b.M u⟫_ℂ = ⟪u,b.M u⟫_ℂ := by
  rw [M_apply,← integral_inner (b.integrable_apply u),← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change conj ⟪u,potential d S x u⟫_ℂ = ⟪u,potential d S x u⟫_ℂ
  rw [inner_conj_symm,potential,ContinuousLinearMap.smul_apply,inner_smul_left,
    inner_smul_right,map_neg,Complex.conj_ofReal,d.symm]

/-- The off-diagonal first moments vanish by translation invariance. -/
def Diagonal (Q : ProbabilityMeasure Ω) (d : Modes.Sample Ω) (S : ℝ) (k : Grid 4) : Prop :=
  ∀ l : Grid 4, l ≠ k →
    (∫ x, ⟪torusOperatorMode 1 l, potential d S x (torusOperatorMode 1 k)⟫_ℂ
      ∂(Q : Measure Ω)) = 0

theorem M_mode (k : Grid 4) (h : Diagonal Q d S k) :
    b.M (torusOperatorMode 1 k) = (b.μ k:ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  simp only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,inner_smul_right,
    orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1)]
  by_cases hl : l = k
  · subst l
    rw [if_pos rfl,mul_one]
    exact (Complex.conj_eq_iff_re.mp (b.M_real _)).symm
  · rw [if_neg hl,mul_zero,M_apply,← integral_inner (b.integrable_apply _)]
    exact h l hl

variable (g : ℝ) (k : Grid 4)

def kernel : UnitTorusOperator := J b.G b.cube (Real.sqrt S) (Real.sqrt S/g)
def heat : UnitTorusOperator := P b.G b.cube (Real.sqrt S/g)
def p₁ (x : Ω) := b.kernel g (b.W x (torusOperatorMode 1 k))
def entry (x : Ω) : ℝ := (⟪torusOperatorMode 1 k,b.W x (b.p₁ g k x)⟫_ℂ).re
def z : ℝ := ∫ x, b.entry g k x ∂(Q : Measure Ω)
def y (x : Ω) := b.W x (b.p₁ g k x) - (b.z g k:ℂ) • torusOperatorMode 1 k
def p₂ (x : Ω) := b.kernel g (b.y g k x)
def tail (x : Ω) := b.heat g (b.W x (torusOperatorMode 1 k) + b.y g k x)
def product (x : Ω) := b.W x (b.p₂ g k x)
def shift : ℝ := S*matrixSymbol b.G k - b.μ k - b.z g k

theorem mp₁ : Measurable (b.p₁ g k) :=
  (b.kernel g).continuous.measurable.comp (b.W_apply measurable_const)

theorem my : Measurable (b.y g k) :=
  (b.W_apply (b.mp₁ g k)).sub measurable_const

theorem mp₂ : Measurable (b.p₂ g k) :=
  (b.kernel g).continuous.measurable.comp (b.my g k)

theorem mtail : Measurable (b.tail g k) :=
  (b.heat g).continuous.measurable.comp ((b.W_apply measurable_const).add (b.my g k))

theorem mproduct : Measurable (b.product g k) :=
  b.W_apply (b.mp₂ g k)

theorem entry_integrable {C : ℝ} (h : Second (Q : Measure Ω) (b.p₁ g k) C) :
    Integrable (b.entry g k) (Q : Measure Ω) := by
  have hm : Measurable (b.entry g k) := Complex.continuous_re.measurable.comp
    ((show Continuous (fun v : UnitTorusL2 => ⟪torusOperatorMode 1 k,v⟫_ℂ)
      from continuous_const.inner continuous_id).measurable.comp (b.W_apply (b.mp₁ g k)))
  refine ((b.square.add (integrable_const (‖b.M‖^2))).add h.integrable).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖b.entry g k x‖ ≤ ‖potential d S x‖^2 + ‖b.M‖^2 + ‖b.p₁ g k x‖^2
  rw [entry,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  refine ((b.W x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (norm_sub_le (potential d S x) b.M) (norm_nonneg _)).trans ?_)
  nlinarith only [sq_nonneg (‖potential d S x‖ - ‖b.p₁ g k x‖),
    sq_nonneg (‖b.M‖ - ‖b.p₁ g k x‖),sq_nonneg ‖potential d S x‖,sq_nonneg ‖b.M‖]

end Source
end Critical.Stay

namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Stay
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω) (d : Modes.Sample Ω)
  (S g K : ℝ) (k : Grid 4)

structure Physical where
  source : Source Q d S
  diagonal : Source.Diagonal Q d S k
  mean : 2*g^2 + |S*matrixSymbol source.G k| + |source.z g k| ≤ |source.μ k|
  total : ‖source.M‖ + |source.shift g k| ≤ K*g^(29/16:ℝ)
  first : Second (Q : Measure Ω) (source.p₁ g k) (K*g^(7/4:ℝ))
  second : Second (Q : Measure Ω) (source.p₂ g k) (K*g^(7/4:ℝ))
  tail : Second (Q : Measure Ω) (source.tail g k) (K*g^(43/8:ℝ))
  product : Second (Q : Measure Ω) (source.product g k) (K*g^(43/8:ℝ))

namespace Physical
variable {Q d S g K k} (h : Physical Q d S g K k) (hs : 0 < S)

def c (x : Ω) : Corrector :=
  Stay.corrector h.source.G h.source.cube (Real.sqrt_pos.mpr hs) (Real.sqrt S/g)
    h.source.M (h.source.W x) k (h.source.μ k) (h.source.z g k) (h.source.M_mode k h.diagonal)

theorem omega (x : Ω) : (h.c hs x).ω = h.source.shift g k := by
  rw [c,corrector_omega,Real.sq_sqrt hs.le]
  rfl

theorem operator (x : Ω) (u : UnitTorusDomain) :
    (h.c hs x).H u = (S:ℂ) • d.A x u := by
  rw [c,corrector_H,Real.sq_sqrt hs.le,d.apply,h.source.principal,smul_add,Source.W,
    ContinuousLinearMap.sub_apply,potential,ContinuousLinearMap.smul_apply,neg_smul]
  abel

theorem mp : Measurable (fun x => ((h.c hs x).p:UnitTorusL2)) :=
  (measurable_const.add (h.source.mp₁ g k)).add (h.source.mp₂ g k)

theorem mr : Measurable (fun x => (h.c hs x).residual) := by
  simp_rw [Corrector.residual_eq,h.omega hs]
  have hu := (h.source.mp₁ g k).add (h.source.mp₂ g k)
  exact ((h.source.mtail g k).neg.sub ((h.source.M.continuous.measurable.comp hu).add
    (measurable_const.smul hu))).sub (h.source.mproduct g k)

theorem z_integrable : Integrable (h.source.entry g k) (Q : Measure Ω) :=
  h.source.entry_integrable g k h.first

def wave (_hg : 0 < g) (hs : 0 < S) : Wave Q d S g K k where
  c := h.c hs
  vector _ := rfl
  operator := h.operator hs
  mean := .of_forall fun x => by
    change 2*g^2 + |(Real.sqrt S)^2 * matrixSymbol h.source.G k| +
      |h.source.z g k| ≤ |h.source.μ k|
    rw [Real.sq_sqrt hs.le]
    exact h.mean
  total := .of_forall fun x => by rw [h.omega hs]; exact h.total
  mp := h.mp hs
  mr := h.mr hs
  first := h.first
  second := h.second
  tail := by
    simp only [c,Stay.corrector,Corrector.tail,Corrector.y,Corrector.p₁,wave_coe]
    simpa only [Source.tail,Source.heat,Source.y,Source.p₁,Source.kernel] using h.tail
  product := by
    simp only [c,Stay.corrector,Corrector.product,Corrector.p₂,Corrector.y,Corrector.p₁,wave_coe]
    simpa only [Source.product,Source.p₂,Source.y,Source.p₁,Source.kernel] using h.product

end Physical
end Critical.Trajectory.FirstContact
