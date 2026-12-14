import PAM4D.NoiseVersion
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# The tested Gaussian heat kernel on the Haar torus

The test on the noise is the spacetime integral of the two actual
massive torus heat kernels against the kernel test. Positivity and
Haar mass control its real L² norm.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

section TestedKernel

variable {L : ℝ} [Fact (0 < L)]

abbrev TorusKernelTest (L : ℝ) := ℝ × (PAMTorus L × PAMTorus L) → ℝ

/-- The massive heat kernel with unit killing rate. -/
def torusMassiveHeat (L : ℝ) [Fact (0 < L)] (t : ℝ) (x : PAMTorus L) : ℝ :=
  Real.exp (-t) * compactTorusHeat4 L t x

theorem torusMassiveHeat_nonneg (L : ℝ) [Fact (0 < L)] (t : ℝ) (x : PAMTorus L) :
    0 ≤ torusMassiveHeat L t x := by
  have hp : 0 ≤ compactTorusHeat4 L t x := ENNReal.toReal_nonneg
  unfold torusMassiveHeat
  positivity

theorem torusMassiveHeat_joint_measurable (L : ℝ) [Fact (0 < L)] :
    Measurable (fun z : ℝ × PAMTorus L ↦ torusMassiveHeat L z.1 z.2) :=
  measurable_fst.neg.exp.mul (compactTorusHeat4_joint_measurable L)

theorem torusMassiveHeat_mass_right {t : ℝ} (ht : 0 < t) (a : PAMTorus L) :
    (∫ x, torusMassiveHeat L t (x - a)) = Real.exp (-t) := by
  rw [integral_sub_right_eq_self (torusMassiveHeat L t) a]
  simp only [torusMassiveHeat, integral_const_mul, compactTorusHeat4_mass L ht, mul_one]

private theorem torusMassiveHeat_neg (t : ℝ) (x : PAMTorus L) :
    torusMassiveHeat L t (-x) = torusMassiveHeat L t x := by
  let y := torusRepresentative4 L x
  have hy : torusProjection4 L y = x := torusProjection4_representative L x
  have hneg : torusProjection4 L (-y) = -torusProjection4 L y := by
    have hzero : torusProjection4 L 0 = 0 := by
      funext i
      rfl
    simpa only [zero_sub, hzero] using torusProjection4_sub L 0 y
  unfold torusMassiveHeat
  rw [← hy, ← hneg, compactTorusHeat4_projection, compactTorusHeat4_projection]
  exact congrArg (Real.exp (-t) * ·) (congrArg ENNReal.toReal (periodHeat4_neg L t y))

theorem torusMassiveHeat_mass_left {t : ℝ} (ht : 0 < t) (a : PAMTorus L) :
    (∫ y, torusMassiveHeat L t (a - y)) = Real.exp (-t) := by
  simp_rw [← neg_sub _ a, torusMassiveHeat_neg]
  exact torusMassiveHeat_mass_right ht a

private theorem integrable_torusMassiveHeat_right {t : ℝ} (ht : 0 < t) (a : PAMTorus L) :
    Integrable (fun x ↦ torusMassiveHeat L t (x - a)) := by
  by_contra h
  have hzero := integral_undef h
  rw [torusMassiveHeat_mass_right ht a] at hzero
  exact (Real.exp_ne_zero _) hzero

private theorem integrable_torusMassiveHeat_left {t : ℝ} (ht : 0 < t) (a : PAMTorus L) :
    Integrable (fun y ↦ torusMassiveHeat L t (a - y)) := by
  by_contra h
  have hzero := integral_undef h
  rw [torusMassiveHeat_mass_left ht a] at hzero
  exact (Real.exp_ne_zero _) hzero

/-- First integrate the input endpoint against the heat kernel from the
noise point. -/
def testedTorusHeatFirst (β : ℝ) (φ : TorusKernelTest L) (t s : ℝ) (a x : PAMTorus L) : ℝ :=
  ∫ y, torusMassiveHeat L (β * s) (a - y) * φ (t, (x, y))

/-- Integrate the output endpoint against the other heat factor. -/
def testedTorusHeatSpatial (β : ℝ) (φ : TorusKernelTest L) (t s : ℝ) (a : PAMTorus L) : ℝ :=
  ∫ x, torusMassiveHeat L (β * (t - s)) (x - a) * testedTorusHeatFirst β φ t s a x

/-- The deterministic test `B_β φ` for the torus white noise, with the
positive-time test supported up to `T`. -/
def testedTorusHeatResponse (β T : ℝ) (φ : TorusKernelTest L) (a : PAMTorus L) : ℝ :=
  ∫ t in Ioo (0 : ℝ) T, ∫ s in Ioo (0 : ℝ) t, testedTorusHeatSpatial β φ t s a

private theorem measurable_torusMassiveHeat_comp {J : Type*} [MeasurableSpace J]
    {t : J → ℝ} {a : J → PAMTorus L} (ht : Measurable t) (ha : Measurable a) :
    Measurable (fun j ↦ torusMassiveHeat L (t j) (a j)) := by
  have hg : Measurable (fun j : J ↦ (t j, a j)) := ht.prodMk ha
  change Measurable ((fun z : ℝ × PAMTorus L ↦ torusMassiveHeat L z.1 z.2) ∘
    (fun j : J ↦ (t j, a j)))
  exact Measurable.comp (torusMassiveHeat_joint_measurable L) hg

set_option maxHeartbeats 450000 in
private theorem measurable_testedTorusHeatFirst {J : Type*} [MeasurableSpace J]
    {β : ℝ} {φ : TorusKernelTest L} (hφ : Measurable φ)
    {t s : J → ℝ} {a x : J → PAMTorus L}
    (ht : Measurable t) (hs : Measurable s) (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun j ↦ testedTorusHeatFirst β φ (t j) (s j) (a j) (x j)) := by
  have htime : Measurable (fun z : J × PAMTorus L ↦ β * s z.1) :=
    measurable_const.mul (hs.comp measurable_fst)
  have hₐ : Measurable (fun z : J × PAMTorus L ↦ a z.1) := ha.comp measurable_fst
  have hᵧ : Measurable (fun z : J × PAMTorus L ↦ z.2) := measurable_snd
  have hloc : Measurable (fun z : J × PAMTorus L ↦ a z.1 - z.2) := hₐ.sub hᵧ
  have hheat : Measurable (fun z : J × PAMTorus L ↦
      torusMassiveHeat L (β * s z.1) (a z.1 - z.2)) :=
    measurable_torusMassiveHeat_comp htime hloc
  have htest : Measurable (fun z : J × PAMTorus L ↦ φ (t z.1, (x z.1, z.2))) :=
    hφ.comp ((ht.comp measurable_fst).prodMk ((hx.comp measurable_fst).prodMk measurable_snd))
  have hm := StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (PAMTorus L)))
    (hheat.mul htest).stronglyMeasurable
  simpa only [testedTorusHeatFirst] using hm.measurable

set_option maxHeartbeats 450000 in
private theorem measurable_testedTorusHeatSpatial {J : Type*} [MeasurableSpace J]
    {β : ℝ} {φ : TorusKernelTest L} (hφ : Measurable φ) {t s : J → ℝ} {a : J → PAMTorus L}
    (ht : Measurable t) (hs : Measurable s) (ha : Measurable a) :
    Measurable (fun j ↦ testedTorusHeatSpatial β φ (t j) (s j) (a j)) := by
  have htime : Measurable (fun z : J × PAMTorus L ↦ β * (t z.1 - s z.1)) :=
    measurable_const.mul ((ht.sub hs).comp measurable_fst)
  have hₐ : Measurable (fun z : J × PAMTorus L ↦ a z.1) := ha.comp measurable_fst
  have hₓ : Measurable (fun z : J × PAMTorus L ↦ z.2) := measurable_snd
  have hloc : Measurable (fun z : J × PAMTorus L ↦ z.2 - a z.1) := hₓ.sub hₐ
  have hheat : Measurable (fun z : J × PAMTorus L ↦
      torusMassiveHeat L (β * (t z.1 - s z.1)) (z.2 - a z.1)) :=
    measurable_torusMassiveHeat_comp htime hloc
  have hfirst : Measurable (fun z : J × PAMTorus L ↦
      testedTorusHeatFirst β φ (t z.1) (s z.1) (a z.1) z.2) :=
    measurable_testedTorusHeatFirst hφ (ht.comp measurable_fst)
      (hs.comp measurable_fst) (ha.comp measurable_fst) measurable_snd
  have hm := StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (PAMTorus L)))
    (hheat.mul hfirst).stronglyMeasurable
  simpa only [testedTorusHeatSpatial] using hm.measurable

private theorem measurable_testedTorusHeatInner {J : Type*} [MeasurableSpace J]
    {β : ℝ} {φ : TorusKernelTest L} (hφ : Measurable φ) {t : J → ℝ} {a : J → PAMTorus L}
    (ht : Measurable t) (ha : Measurable a) :
    Measurable (fun j ↦ ∫ s in Ioo (0 : ℝ) (t j), testedTorusHeatSpatial β φ (t j) s (a j)) := by
  classical
  have hset : MeasurableSet {z : J × ℝ | (0 : ℝ) < z.2 ∧ z.2 < t z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (ht.comp measurable_fst))
  have hF : Measurable (fun z : J × ℝ ↦
      if 0 < z.2 ∧ z.2 < t z.1 then testedTorusHeatSpatial β φ (t z.1) z.2 (a z.1) else 0) :=
    Measurable.ite hset (measurable_testedTorusHeatSpatial hφ (ht.comp measurable_fst)
      measurable_snd (ha.comp measurable_fst)) measurable_const
  have hm := hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have he (j : J) : (∫ s : ℝ,
      (if 0 < s ∧ s < t j then testedTorusHeatSpatial β φ (t j) s (a j) else 0)) =
      ∫ s in Ioo (0 : ℝ) (t j), testedTorusHeatSpatial β φ (t j) s (a j) := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with s
    simp [Set.indicator]
  simpa only [he] using hm.measurable

theorem testedTorusHeatResponse_measurable {β T : ℝ} {φ : TorusKernelTest L}
    (hφ : Measurable φ) : Measurable (testedTorusHeatResponse β T φ) := by
  have hme : Measurable (fun z : PAMTorus L × ℝ ↦
      ∫ s in Ioo (0 : ℝ) z.2, testedTorusHeatSpatial β φ z.2 s z.1) :=
    measurable_testedTorusHeatInner hφ measurable_snd measurable_fst
  exact (StronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioo 0 T)) hme.stronglyMeasurable).measurable

private theorem testedTorusHeatSpatial_abs_le {β B t s : ℝ} {φ : TorusKernelTest L}
    (hβ : 0 < β) (hs₀ : 0 < s) (hst : s < t) (hB₀ : 0 ≤ B)
    (hB : ∀ z, |φ z| ≤ B) (a : PAMTorus L) :
    |testedTorusHeatSpatial β φ t s a| ≤ B := by
  have hs : 0 < β * s := mul_pos hβ hs₀
  have hts : 0 < β * (t - s) := mul_pos hβ (sub_pos.mpr hst)
  have hy (x : PAMTorus L) : |testedTorusHeatFirst β φ t s a x| ≤ B := by
    change ‖∫ y, torusMassiveHeat L (β * s) (a - y) * φ (t, (x, y))‖ ≤ _
    have hI := (integrable_torusMassiveHeat_left hs a).mul_const B
    have hbound := norm_integral_le_of_norm_le
      (f := fun y : PAMTorus L ↦ torusMassiveHeat L (β * s) (a - y) * φ (t, (x, y)))
      hI (Eventually.of_forall fun y ↦ by
        rw [norm_mul, Real.norm_of_nonneg (torusMassiveHeat_nonneg _ _ _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB (t, (x, y))) (torusMassiveHeat_nonneg _ _ _))
    rw [integral_mul_const, torusMassiveHeat_mass_left hs a] at hbound
    exact hbound.trans (mul_le_of_le_one_left hB₀ (Real.exp_le_one_iff.mpr (by linarith)))
  change ‖∫ x, torusMassiveHeat L (β * (t - s)) (x - a) * testedTorusHeatFirst β φ t s a x‖ ≤ _
  have hI := (integrable_torusMassiveHeat_right hts a).mul_const B
  have hbound := norm_integral_le_of_norm_le
    (f := fun x : PAMTorus L ↦ torusMassiveHeat L (β * (t - s)) (x - a) * testedTorusHeatFirst β φ t s a x)
    hI (Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (torusMassiveHeat_nonneg _ _ _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hy x) (torusMassiveHeat_nonneg _ _ _))
  rw [integral_mul_const, torusMassiveHeat_mass_right hts a] at hbound
  exact hbound.trans (mul_le_of_le_one_left hB₀ (Real.exp_le_one_iff.mpr (by linarith)))

private theorem abs_integral_Ioo_le {f : ℝ → ℝ} {T B : ℝ} (hT : 0 ≤ T)
    (hB : ∀ t ∈ Ioo (0 : ℝ) T, |f t| ≤ B) :
    |∫ t in Ioo (0 : ℝ) T, f t| ≤ T * B := by
  have hm : volume (Ioo (0 : ℝ) T) < ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)) :=
    ⟨by simp [hm]⟩
  change ‖∫ t in Ioo (0 : ℝ) T, f t‖ ≤ _
  have hi : ∫ t in Ioo (0 : ℝ) T, (B : ℝ) = T * B := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT]
  rw [← hi]
  exact norm_integral_le_of_norm_le (integrable_const B)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using hB t ht))

/-- The deterministic test on the noise is bounded uniformly in the
spatial noise point and in the torus size. -/
theorem testedTorusHeatResponse_abs_le {β T B : ℝ} {φ : TorusKernelTest L}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (hB : ∀ z, |φ z| ≤ B) (a : PAMTorus L) :
    |testedTorusHeatResponse β T φ a| ≤ T * (T * B) := by
  apply abs_integral_Ioo_le hT
  intro t ht
  refine (abs_integral_Ioo_le ht.1.le (fun s hs ↦
    testedTorusHeatSpatial_abs_le hβ hs.1 hs.2 hB₀ hB a)).trans ?_
  exact mul_le_mul_of_nonneg_right ht.2.le hB₀

/-- The tested kernel defines an actual real square-integrable function
of the spatial noise variable. -/
def testedTorusHeatLp {β T B : ℝ} {φ : TorusKernelTest L}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B)
    (hφ : Measurable φ) (hB : ∀ z, |φ z| ≤ B) :
    Lp ℝ 2 (volume : Measure (PAMTorus L)) :=
  (MemLp.of_bound (testedTorusHeatResponse_measurable hφ).aestronglyMeasurable
    (T * (T * B)) (Eventually.of_forall fun a ↦
      by simpa only [Real.norm_eq_abs] using testedTorusHeatResponse_abs_le hβ hT hB₀ hB a)).toLp _

theorem testedTorusHeatLp_coeFn {β T B : ℝ} {φ : TorusKernelTest L}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B)
    (hφ : Measurable φ) (hB : ∀ z, |φ z| ≤ B) :
    (⇑(testedTorusHeatLp hβ hT hB₀ hφ hB)) =ᵐ[volume] testedTorusHeatResponse β T φ :=
  MemLp.coeFn_toLp _

/-- The tested limit distribution is the evaluation of the same real
white-noise law at the deterministic heat response. -/
def testedTorusGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {β T B : ℝ} {φ : TorusKernelTest L}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B)
    (hφ : Measurable φ) (hB : ∀ z, |φ z| ≤ B) :
    Ω → ℝ :=
  W.evaluate (testedTorusHeatLp hβ hT hB₀ hφ hB)

theorem testedTorusGaussian_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {β T B : ℝ} {φ : TorusKernelTest L}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B)
    (hφ : Measurable φ) (hB : ∀ z, |φ z| ≤ B) :
    Measurable (testedTorusGaussian W hβ hT hB₀ hφ hB) :=
  W.measurable_evaluate _

/-- Covariance of two actual tested heat-kernel Gaussian evaluations.
Both components use the same white noise, even if their time cutoffs differ. -/
theorem testedTorusGaussian_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {β T U B D : ℝ} {φ ψ : TorusKernelTest L}
    (hβ : 0 < β) (hT : 0 ≤ T) (hU : 0 ≤ U) (hB₀ : 0 ≤ B) (hD₀ : 0 ≤ D)
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hB : ∀ z, |φ z| ≤ B) (hD : ∀ z, |ψ z| ≤ D) :
    (∫ ω, testedTorusGaussian W hβ hT hB₀ hφ hB ω *
        testedTorusGaussian W hβ hU hD₀ hψ hD ω ∂P) =
      ∫ a, testedTorusHeatResponse β T φ a * testedTorusHeatResponse β U ψ a := by
  unfold testedTorusGaussian
  rw [W.integral_noise_product, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testedTorusHeatLp_coeFn hβ hT hB₀ hφ hB,
    testedTorusHeatLp_coeFn hβ hU hD₀ hψ hD] with a h₁ h₂
  simp [h₁, h₂, real_inner_comm, mul_comm]

/-- On every fixed positive-time support the tested Gaussian is bounded
in quadratic mean by the supremum of the spacetime test. -/
theorem testedTorusGaussian_secondMoment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {β T B : ℝ} {φ : TorusKernelTest L}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B)
    (hφ : Measurable φ) (hB : ∀ z, |φ z| ≤ B) :
    (∫ ω, testedTorusGaussian W hβ hT hB₀ hφ hB ω ^ 2 ∂P) ≤
      L ^ 4 * (T * (T * B)) ^ 2 := by
  simp only [pow_two]
  rw [testedTorusGaussian_covariance W hβ hT hT hB₀ hB₀ hφ hφ hB hB]
  let C := T * (T * B)
  have hbound (a : PAMTorus L) : testedTorusHeatResponse β T φ a ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (testedTorusHeatResponse_abs_le hβ hT hB₀ hB a) 2
  change (∫ a, testedTorusHeatResponse β T φ a * testedTorusHeatResponse β T φ a) ≤ L ^ 4 * (C * C)
  simp only [← sq]
  have h := integral_mono_of_nonneg (μ := (volume : Measure (PAMTorus L)))
    (Eventually.of_forall fun a : PAMTorus L ↦ sq_nonneg (testedTorusHeatResponse β T φ a))
    (integrable_const (C ^ 2)) (Eventually.of_forall hbound)
  exact h.trans_eq (by rw [integral_const, smul_eq_mul, measureReal_def, torusVolume4 L,
    ENNReal.toReal_ofReal (by positivity)])

/-- The common white noise gives a joint centered Gaussian law for each
finite collection of torus tests. -/
theorem testedTorusGaussian_finiteLaw {Ω : Type*} {J : Type} [MeasurableSpace Ω] [Fintype J] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (B : J → ℝ) (φ : J → TorusKernelTest L)
    (hB₀ : ∀ j, 0 ≤ B j) (hφ : ∀ j, Measurable (φ j))
    (hB : ∀ j z, |φ j z| ≤ B j) :
    ∃ (d : ℕ) (A : J → Fin d → ℝ),
      P.map (fun ω j ↦ testedTorusGaussian W hβ hT (hB₀ j) (hφ j) (hB j) ω) =
        (uvGaussianArray (ι := Fin d)).map (fun x j ↦ ∑ k : Fin d, A j k * x k) ∧
      ∀ i j, (∑ k : Fin d, A i k * A j k) =
        ∫ a, testedTorusHeatResponse β T (φ i) a * testedTorusHeatResponse β T (φ j) a := by
  obtain ⟨d, A, hLaw, hCov⟩ :=
    W.finiteLaw (I := J) (fun j ↦ testedTorusHeatLp hβ hT (hB₀ j) (hφ j) (hB j))
  refine ⟨d, A, hLaw, ?_⟩
  intro i j
  rw [hCov, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testedTorusHeatLp_coeFn hβ hT (hB₀ i) (hφ i) (hB i),
    testedTorusHeatLp_coeFn hβ hT (hB₀ j) (hφ j) (hB j)] with a h₁ h₂
  simp [h₁, h₂, real_inner_comm, mul_comm]

end TestedKernel

section FourierApproximation

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} {P : Measure Ω}

/-- Continuity of the actual random Gaussian evaluation in the quadratic
mean. The identification is from the white-noise increment formula. -/
theorem WhiteNoiseLaw.tendsto_square_increment {ι : Type*} {l : Filter ι}
    (W : WhiteNoiseLaw ν P) {g : ι → Lp ℝ 2 ν} {h : Lp ℝ 2 ν}
    (hg : Tendsto g l (𝓝 h)) :
    Tendsto (fun n ↦ ∫ ω, (W.evaluate (g n) ω - W.evaluate h ω) ^ 2 ∂P) l (𝓝 0) := by
  simp_rw [fun n ↦ (W.square_increment (g n) h).2]
  have hc : Tendsto (fun _ : ι ↦ h) l (𝓝 h) := tendsto_const_nhds
  simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
    (hg.sub hc).norm.pow 2

open UnitAddTorus

attribute [local instance] Real.fact_zero_lt_one

/-- In the unit-period case the physical torus volume is the product
of the same probability Haar measures used by the Fourier basis. -/
theorem unitTorus_volume_eq_productHaar (d : Type*) [Fintype d] :
    (volume : Measure (UnitAddTorus d)) =
      Measure.pi (fun _ : d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  change Measure.pi (fun _ : d ↦ (volume : Measure UnitAddCircle)) = _
  rw [h]

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Truncated real Fourier projection on the unit torus, obtained by
complex Fourier expansion and taking its real part in L². -/
def unitTorusRealFourierTrunc {d : Type*} [Fintype d] (S : Finset (d → ℤ))
    (g : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    Lp ℝ 2 (volume : Measure (UnitAddTorus d)) :=
  let gC := Complex.ofRealCLM.compLp g
  Complex.reCLM.compLp (∑ k ∈ S, mFourierCoeff (⇑gC) k • mFourierLp 2 k)

theorem unitTorusRealFourierTrunc_tendsto {d : Type*} [Fintype d]
    (g : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    Tendsto (fun S ↦ unitTorusRealFourierTrunc S g) atTop (𝓝 g) := by
  let gC : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) := Complex.ofRealCLM.compLp g
  have hgC : Complex.reCLM.compLp gC = g := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp gC, Complex.ofRealCLM.coeFn_compLp g] with x hx hy
    rw [hx, show gC x = Complex.ofRealCLM (g x) from hy]
    simp
  have hcont : Continuous (Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus d))) :=
    (Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus d))).continuous
  have hsum : Tendsto (fun S : Finset (d → ℤ) ↦ ∑ k ∈ S, mFourierCoeff (⇑gC) k • mFourierLp 2 k)
      atTop (𝓝 gC) := hasSum_mFourier_series_L2 gC
  have h := hcont.continuousAt.tendsto.comp hsum
  change Tendsto (fun S ↦ unitTorusRealFourierTrunc S g) atTop (𝓝 (Complex.reCLM.compLp gC)) at h
  rwa [hgC] at h

/-- Actual unit-torus Fourier cutoffs converge in quadratic mean for every
white-noise test, in particular the tested heat response above. -/
theorem unitTorusGaussian_fourier_truncation {d : Type*} [Fintype d]
    (W : WhiteNoiseLaw (volume : Measure (UnitAddTorus d)) P)
    (g : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    Tendsto (fun S ↦ ∫ ω, (W.evaluate (unitTorusRealFourierTrunc S g) ω -
      W.evaluate g ω) ^ 2 ∂P) atTop (𝓝 0) :=
  W.tendsto_square_increment (unitTorusRealFourierTrunc_tendsto g)

/-- The tested kernel on the physical unit torus, viewed in the equivalent
Haar convention of the Fourier basis. -/
def unitTorusHeatFourierTest {β T B : ℝ} {φ : TorusKernelTest 1}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B)
    (hφ : Measurable φ) (hB : ∀ z, |φ z| ≤ B) :
    Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 4))) :=
  cast (congrArg (fun ν : Measure (UnitAddTorus (Fin 4)) ↦ ↥(Lp ℝ 2 ν))
    (unitTorus_volume_eq_productHaar (Fin 4)))
    (testedTorusHeatLp hβ hT hB₀ hφ hB)

/-- Quadratic-mean convergence of the actual finite Fourier sums of
the unit-torus parabolic Gaussian kernel after spacetime testing. -/
theorem testedTorusGaussian_unit_fourier_truncation
    (W : WhiteNoiseLaw (volume : Measure (UnitAddTorus (Fin 4))) P)
    {β T B : ℝ} {φ : TorusKernelTest 1} (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B)
    (hφ : Measurable φ) (hB : ∀ z, |φ z| ≤ B) :
    let g := unitTorusHeatFourierTest hβ hT hB₀ hφ hB
    Tendsto (fun S ↦ ∫ ω, (W.evaluate (unitTorusRealFourierTrunc S g) ω -
      W.evaluate g ω) ^ 2 ∂P) atTop (𝓝 0) :=
  unitTorusGaussian_fourier_truncation W _

end FourierApproximation

end PAM4D
