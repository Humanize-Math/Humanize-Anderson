import Critical.StayTrace
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Supremum control of the second corrector

The short Green operator is the average of the massive heat operators
up to time S/g², multiplied by g⁻². The ball of essentially bounded
functions is convex and closed in L², so the same pointwise bound holds
for this average. We estimate the subtracted entry by the same uniform
bound as the uncentered product.
-/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

def supBall (A : ℝ) : Set UnitTorusL2 :=
  {f | ∀ᵐ y ∂(volume : Measure UnitTorus), ‖f y‖ ≤ A}

theorem supBall_closed (A : ℝ) : IsClosed (supBall A) := by
  apply IsSeqClosed.isClosed
  intro u f hu hf
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have h : ∀ᵐ y ∂(volume : Measure UnitTorus), ∀ i, ‖u (n i) y‖ ≤ A :=
    ae_all_iff.mpr fun i => hu (n i)
  filter_upwards [h,hn] with y hy hlim
  exact le_of_tendsto hlim.norm (.of_forall hy)

theorem supBall_convex (A : ℝ) : Convex ℝ (supBall A) := by
  intro f hf g hg r s hr hs hrs
  filter_upwards [hf,hg,Lp.coeFn_smul r f,Lp.coeFn_smul s g,
    Lp.coeFn_add (r • f) (s • g)] with y hy hy' he he' h
  rw [h,Pi.add_apply,he,he',Pi.smul_apply,Pi.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hy hr) (mul_le_mul_of_nonneg_left hy' hs)).trans_eq ?_
  rw [← add_mul,hrs,one_mul]

theorem supBall_norm {A : ℝ} (ha : 0 ≤ A) {f : UnitTorusL2} (hf : f ∈ supBall A) :
    ‖f‖ ≤ A := by
  change ∀ᵐ y ∂(volume : Measure UnitTorus), ‖f y‖ ≤ A at hf
  apply (sq_le_sq₀ (norm_nonneg _) ha).mp
  rw [← complexL2_integral_norm_sq]
  refine (integral_mono_ae ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide))
    (integrable_const (A^2)) (hf.mono fun _ h => pow_le_pow_left₀ (norm_nonneg _) h 2)).trans_eq ?_
  simp

theorem supBall_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {F : X → UnitTorusL2} {A : ℝ} (ha : 0 ≤ A)
    (hm : Measurable F) (hf : ∀ᵐ x ∂μ, F x ∈ supBall A) : Integrable F μ :=
  (integrable_const A).mono' hm.aestronglyMeasurable (hf.mono fun _ h => supBall_norm ha h)

def heatAt (G : KineticMatrix) (hG : matrixCube G (1/8)) (t : ℝ) : UnitTorusOperator :=
  torusFourierMultiplier (fun k => (freeHeatSymbol (max 0 t) (matrixSymbol G k) : ℂ))
    zero_le_one fun k => by
      rw [Complex.norm_real,Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le]
      exact freeHeatSymbol_le_one (le_max_left _ _) ((matrixHeat G hG).pos k).le

def HeatMaximum (G : KineticMatrix) (hG : matrixCube G (1/8)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ (f : UnitTorusL2) {A : ℝ}, 0 ≤ A →
    (∀ᵐ y ∂(volume : Measure UnitTorus), ‖f y‖ ≤ A) →
    ∀ᵐ y ∂(volume : Measure UnitTorus), ‖heatAt G hG t f y‖ ≤ A

theorem measurable_by_fourier {X : Type*} [MeasurableSpace X] (F : X → UnitTorusL2)
    (h : ∀ k, Measurable (fun x => (torusOperatorFourierBasis 1).repr (F x) k)) :
    Measurable F := by
  let e := torusOperatorFourierBasis 1
  refine measurable_of_tendsto_metrizable' (f := fun t : Finset (Grid 4) => fun x =>
    ∑ k ∈ t, e.repr (F x) k • e k) atTop (fun t => ?_) (tendsto_pi_nhds.mpr fun x =>
      e.hasSum_repr (F x))
  exact Finset.measurable_sum t fun k _ => (h k).smul measurable_const

theorem heatAt_measurable (G : KineticMatrix) (hG : matrixCube G (1/8)) (f : UnitTorusL2) :
    Measurable (fun t => heatAt G hG t f) := by
  apply measurable_by_fourier
  intro k
  simp only [heatAt,torusFourierMultiplier_repr,freeHeatSymbol]
  exact (show Continuous _ by fun_prop).measurable

private def unitTime : Measure ℝ := volume.restrict (Set.Ioc 0 1)

private instance : IsProbabilityMeasure unitTime := by
  constructor
  simp [unitTime,Real.volume_Ioc]

private theorem scalar_average {T r : ℝ} (ht : 0 < T) (hl : 0 < r) :
    (∫ t, freeHeatSymbol (max 0 (t*T)) r ∂unitTime) = cutoffGreenSymbol T r / T := by
  have he : (fun t => freeHeatSymbol (max 0 (t*T)) r) =ᵐ[unitTime]
      (fun t => Real.exp (t * -(T*r))) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht'
    rw [max_eq_right (mul_nonneg ht'.1.le ht.le),freeHeatSymbol]
    congr 1
    ring
  rw [integral_congr_ae he,unitTime,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr (mul_pos ht hl).ne'),
    integral_exp,smul_eq_mul,one_mul,zero_mul,Real.exp_zero,cutoffGreenSymbol,freeHeatSymbol,neg_mul]
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S g : ℝ} (b : Source Q d S)

theorem kernel_sup (hs : 0 < S) (hg : 0 < g) (hh : HeatMaximum b.G b.cube)
    (f : UnitTorusL2) {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖f y‖ ≤ A) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), ‖b.kernel g f y‖ ≤ A / g^2 := by
  let T := S/g^2
  have ht : 0 < T := div_pos hs (sq_pos_of_pos hg)
  let F (t : ℝ) := heatAt b.G b.cube (t*T) f
  have hm : Measurable F :=
    (heatAt_measurable b.G b.cube f).comp (measurable_id.mul_const T)
  have hf' : ∀ᵐ t ∂unitTime, F t ∈ supBall A := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht'
    exact hh _ (mul_nonneg ht'.1.le ht.le) f ha hf
  have hi := supBall_integrable ha hm hf'
  let u := ∫ t, F t ∂unitTime
  have hu : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖u y‖ ≤ A :=
    (supBall_convex A).integral_mem (supBall_closed A) hf' hi
  have he : b.kernel g f = (((g^2)⁻¹:ℝ):ℂ) • u := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    have hv : (torusOperatorFourierBasis 1).repr u k =
        ((cutoffGreenSymbol T (matrixSymbol b.G k) / T : ℝ):ℂ) *
          (torusOperatorFourierBasis 1).repr f k := by
      rw [show (torusOperatorFourierBasis 1).repr u k =
        ∫ t, (torusOperatorFourierBasis 1).repr (F t) k ∂unitTime by
          simp only [HilbertBasis.repr_apply_apply,u,integral_inner hi]]
      simp_rw [F,heatAt,torusFourierMultiplier_repr]
      rw [integral_mul_const,integral_complex_ofReal,
        scalar_average (r := matrixSymbol b.G k) ht ((matrixHeat b.G b.cube).pos k)]
    rw [b.kernel_repr hg hs,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hv,
      ← mul_assoc,← Complex.ofReal_mul,greenSymbol]
    congr 2
    dsimp only [T]
    field_simp
  rw [he]
  filter_upwards [hu,Lp.coeFn_smul (((g^2)⁻¹:ℝ):ℂ) u] with y hy h
  rw [h,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

theorem p₂_sup (k : Grid 4) {C : ℝ} (hs : 0 < S) (hg : 0 < g) (hc : 0 ≤ C)
    (hh : HeatMaximum b.G b.cube)
    (hw : ∀ᵐ x ∂(Q : Measure Ω), ∀ (f : UnitTorusL2) {A : ℝ}, 0 ≤ A →
      (∀ᵐ y ∂(volume : Measure UnitTorus), ‖f y‖ ≤ A) →
      ∀ᵐ y ∂(volume : Measure UnitTorus), ‖b.W x f y‖ ≤ C*A) :
    ∀ᵐ x ∂(Q : Measure Ω), ∀ᵐ y ∂(volume : Measure UnitTorus),
      ‖b.p₂ g k x y‖ ≤ (2*C^2) / g^4 := by
  have hu : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖torusOperatorMode 1 k y‖ ≤ 1 := by
    filter_upwards [torusOperatorMode_coe (L := 1) k] with y hy
    simp [hy,torusOperatorModeFn,norm_prod,Circle.norm_coe]
  have hv : ∀ᵐ x ∂(Q : Measure Ω), b.W x (b.p₁ g k x) ∈ supBall (C^2/g^2) := by
    filter_upwards [hw] with x hx
    have h₁ := b.kernel_sup hs hg hh _ (mul_nonneg hc zero_le_one) (hx _ zero_le_one hu)
    rw [mul_one] at h₁
    rw [show C^2 / g^2 = C * (C / g^2) by ring]
    exact hx _ (by positivity : 0 ≤ C / g^2) h₁
  have hz : |b.z g k| ≤ C^2/g^2 := by
    rw [← Real.norm_eq_abs,z]
    refine (norm_integral_le_of_norm_le (integrable_const (C^2/g^2)) ?_).trans_eq (by simp)
    filter_upwards [hv] with x hx
    rw [entry,Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
    exact supBall_norm (by positivity) hx
  filter_upwards [hv] with x hx
  have hy : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖b.y g k x y‖ ≤ 2*(C^2/g^2) := by
    filter_upwards [hx,hu,Lp.coeFn_smul (b.z g k:ℂ) (torusOperatorMode 1 k),
      Lp.coeFn_sub (b.W x (b.p₁ g k x)) ((b.z g k:ℂ) • torusOperatorMode 1 k)]
      with y h h' h₁ h₂
    rw [Source.y,h₂,Pi.sub_apply,h₁,Pi.smul_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,two_mul]
    exact add_le_add h ((mul_le_mul hz h' (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  rw [show (2*C^2)/g^4 = 2*(C^2/g^2)/g^2 by ring]
  exact b.kernel_sup hs hg hh _ (by positivity : 0 ≤ 2*(C^2/g^2)) hy

end Critical.Stay.Source
