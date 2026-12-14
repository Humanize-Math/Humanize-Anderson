import PAM4D.WholeGaussianSobolev
import PAM4D.HeatFourier
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Fixed-torus Gaussian Fourier realization with continuous time frequency
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

private theorem heat_measurable_comp {J : Type*} [MeasurableSpace J]
    {t : J → ℝ} {a : J → PAMTorus L} (ht : Measurable t) (ha : Measurable a) :
    Measurable (fun z ↦ torusMassiveHeat L (t z) (a z)) := by
  change Measurable ((fun z : ℝ × PAMTorus L ↦ torusMassiveHeat L z.1 z.2) ∘
    (fun z : J ↦ (t z, a z)))
  exact (torusMassiveHeat_joint_measurable L).comp (ht.prodMk ha)

private theorem testedTorusHeatFirst_measurable_family {J D : Type*}
    [MeasurableSpace J] [MeasurableSpace D] {β : ℝ} {φ : D → TorusKernelTest L}
    (hφ : Measurable (Function.uncurry φ)) {d : J → D} (hd : Measurable d)
    {t s : J → ℝ} (ht : Measurable t) (hs : Measurable s)
    {a x : J → PAMTorus L} (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun j ↦ testedTorusHeatFirst β (φ (d j)) (t j) (s j) (a j) (x j)) := by
  have hheat : Measurable (fun z : J × PAMTorus L ↦ torusMassiveHeat L
      (β * s z.1) (a z.1 - z.2)) :=
    heat_measurable_comp (measurable_const.mul (hs.comp measurable_fst))
      ((ha.comp measurable_fst).sub measurable_snd)
  have htest : Measurable (fun z : J × PAMTorus L ↦ φ (d z.1) (t z.1, (x z.1, z.2))) :=
    hφ.comp ((hd.comp measurable_fst).prodMk ((ht.comp measurable_fst).prodMk
      ((hx.comp measurable_fst).prodMk measurable_snd)))
  exact ((hheat.mul htest).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (PAMTorus L)))).measurable

private theorem testedTorusHeatSpatial_measurable_family {J D : Type*}
    [MeasurableSpace J] [MeasurableSpace D] {β : ℝ} {φ : D → TorusKernelTest L}
    (hφ : Measurable (Function.uncurry φ)) {d : J → D} (hd : Measurable d)
    {t s : J → ℝ} (ht : Measurable t) (hs : Measurable s)
    {a : J → PAMTorus L} (ha : Measurable a) :
    Measurable (fun j ↦ testedTorusHeatSpatial β (φ (d j)) (t j) (s j) (a j)) := by
  have hheat : Measurable (fun z : J × PAMTorus L ↦ torusMassiveHeat L
      (β * (t z.1 - s z.1)) (z.2 - a z.1)) :=
    heat_measurable_comp (measurable_const.mul ((ht.sub hs).comp measurable_fst))
      (measurable_snd.sub (ha.comp measurable_fst))
  have hfirst : Measurable (fun z : J × PAMTorus L ↦
      testedTorusHeatFirst β (φ (d z.1)) (t z.1) (s z.1) (a z.1) z.2) :=
    testedTorusHeatFirst_measurable_family hφ (hd.comp measurable_fst)
      (ht.comp measurable_fst) (hs.comp measurable_fst) (ha.comp measurable_fst) measurable_snd
  exact ((hheat.mul hfirst).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (PAMTorus L)))).measurable

private theorem testedTorusHeatInner_measurable_family {J D : Type*}
    [MeasurableSpace J] [MeasurableSpace D] {β : ℝ} {φ : D → TorusKernelTest L}
    (hφ : Measurable (Function.uncurry φ)) {d : J → D} (hd : Measurable d)
    {t : J → ℝ} (ht : Measurable t) {a : J → PAMTorus L} (ha : Measurable a) :
    Measurable (fun z ↦ ∫ s in Ioo (0 : ℝ) (t z),
      testedTorusHeatSpatial β (φ (d z)) (t z) s (a z)) := by
  classical
  have hset : MeasurableSet {z : J × ℝ | (0 : ℝ) < z.2 ∧ z.2 < t z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (ht.comp measurable_fst))
  have hF : Measurable (fun z : J × ℝ ↦
      if 0 < z.2 ∧ z.2 < t z.1
      then testedTorusHeatSpatial β (φ (d z.1)) (t z.1) z.2 (a z.1) else 0) :=
    Measurable.ite hset (testedTorusHeatSpatial_measurable_family hφ (hd.comp measurable_fst)
      (ht.comp measurable_fst) measurable_snd (ha.comp measurable_fst)) measurable_const
  have hm := (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have he (j : J) : (∫ s : ℝ,
      (if 0 < s ∧ s < t j then testedTorusHeatSpatial β (φ (d j)) (t j) s (a j) else 0)) =
      ∫ s in Ioo (0 : ℝ) (t j), testedTorusHeatSpatial β (φ (d j)) (t j) s (a j) := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with s
    simp [Set.indicator]
  simpa only [he] using hm

/-- The deterministic torus heat response is measurable jointly in a
jointly measurable family of tests and the noise point. -/
theorem testedTorusHeatResponse_measurable_family {D : Type*} [MeasurableSpace D]
    {β T : ℝ} {φ : D → TorusKernelTest L} (hφ : Measurable (Function.uncurry φ)) :
    Measurable (fun z : D × PAMTorus L ↦ testedTorusHeatResponse β T (φ z.1) z.2) := by
  have hme : Measurable (fun z : (D × PAMTorus L) × ℝ ↦ ∫ s in Ioo (0 : ℝ) z.2,
      testedTorusHeatSpatial β (φ z.1.1) z.2 s z.1.2) :=
    testedTorusHeatInner_measurable_family hφ (measurable_fst.comp measurable_fst)
      measurable_snd (measurable_snd.comp measurable_fst)
  exact (hme.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioo 0 T))).measurable

abbrev TorusRealTimeFrequency := ℝ × Grid 8

/-- Lebesgue measure on the angular time frequency and counting measure on
the eight spatial Fourier modes. -/
def torusRealTimeFrequencyMeasure : Measure TorusRealTimeFrequency :=
  (volume : Measure ℝ).prod Measure.count

local instance : SigmaFinite torusRealTimeFrequencyMeasure := by
  unfold torusRealTimeFrequencyMeasure
  infer_instance

private def torusRealTimePhase (L : ℝ) [Fact (0 < L)] (k : TorusRealTimeFrequency)
    (z : ℝ × (PAMTorus L × PAMTorus L)) : ℝ :=
  k.1 * z.1 +
    (∑ j : Fin 4, gridPoint (2 * Real.pi / L) k.2 (Fin.castAdd 4 j) *
      torusRepresentative4 L z.2.1 j) +
    ∑ j : Fin 4, gridPoint (2 * Real.pi / L) k.2 (Fin.natAdd 4 j) *
      torusRepresentative4 L z.2.2 j

def torusRealTimeCharacter (L : ℝ) [Fact (0 < L)] (k : TorusRealTimeFrequency)
    (z : ℝ × (PAMTorus L × PAMTorus L)) : ℂ :=
  Complex.exp (-Complex.I * (torusRealTimePhase L k z : ℂ))

theorem torusRealTimeCharacter_eq_product (k : TorusRealTimeFrequency)
    (z : ℝ × (PAMTorus L × PAMTorus L)) :
    torusRealTimeCharacter L k z =
      Complex.exp (-Complex.I * ((k.1 * z.1 : ℝ) : ℂ)) *
        compactTorusCharacter L (fun j ↦ k.2 (Fin.castAdd 4 j)) z.2.1 *
        compactTorusCharacter L (fun j ↦ k.2 (Fin.natAdd 4 j)) z.2.2 := by
  unfold torusRealTimeCharacter torusRealTimePhase compactTorusCharacter spatialCharacter
  simp only [Complex.ofReal_add, Complex.ofReal_sum, mul_add, Complex.exp_add, periodicFrequency, gridPoint]

private theorem torusRealTimeCharacter_measurable :
    Measurable (Function.uncurry (torusRealTimeCharacter L)) := by
  let Z := TorusRealTimeFrequency × (ℝ × (PAMTorus L × PAMTorus L))
  have hr : Measurable (fun z : TorusRealTimeFrequency × (ℝ × (PAMTorus L × PAMTorus L)) ↦
      z.1.1 * z.2.1) :=
    (measurable_fst.comp measurable_fst).mul (measurable_fst.comp measurable_snd)
  have hk (i : Fin 8) : Measurable (fun z : Z ↦ gridPoint (2 * Real.pi / L) z.1.2 i) :=
    (measurable_of_countable (fun k : Grid 8 ↦ gridPoint (2 * Real.pi / L) k i)).comp
      (measurable_snd.comp measurable_fst)
  have hx : Measurable (fun z : Z ↦ torusRepresentative4 L z.2.2.1) :=
    (torusRepresentative4_measurable L).comp ((measurable_fst.comp measurable_snd).comp measurable_snd)
  have hy : Measurable (fun z : Z ↦ torusRepresentative4 L z.2.2.2) :=
    (torusRepresentative4_measurable L).comp ((measurable_snd.comp measurable_snd).comp measurable_snd)
  have hp : Measurable (fun z : Z ↦ torusRealTimePhase L z.1 z.2) := by
    unfold torusRealTimePhase
    exact (hr.add (Finset.measurable_sum _ fun j _ ↦ (hk (Fin.castAdd 4 j)).mul
      ((measurable_pi_apply j).comp hx))).add
        (Finset.measurable_sum _ fun j _ ↦ (hk (Fin.natAdd 4 j)).mul ((measurable_pi_apply j).comp hy))
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hp).const_mul (-Complex.I))

private theorem torusRealTimeCharacter_norm (k : TorusRealTimeFrequency)
    (z : ℝ × (PAMTorus L × PAMTorus L)) : ‖torusRealTimeCharacter L k z‖ = 1 := by
  rw [torusRealTimeCharacter_eq_product]
  simp [Complex.norm_exp, Complex.mul_re, norm_mul, compactTorusCharacter_norm]

/-- The two real Fourier tests at an angular time frequency and an
eight-dimensional spatial lattice mode. The cutoff is in physical time. -/
def torusRealTimeFourierTest (χ : ℝ → ℝ) (im : Bool) (k : TorusRealTimeFrequency) :
    TorusKernelTest L := fun z ↦ χ z.1 *
  if im then (torusRealTimeCharacter L k z).im else (torusRealTimeCharacter L k z).re

theorem torusRealTimeFourierTest_measurable_family {χ : ℝ → ℝ} (hχ : Measurable χ) (im : Bool) :
    Measurable (Function.uncurry (torusRealTimeFourierTest (L := L) χ im)) := by
  have hm := torusRealTimeCharacter_measurable (L := L)
  cases im
  · exact (hχ.comp (measurable_fst.comp measurable_snd)).mul (Complex.continuous_re.measurable.comp hm)
  · exact (hχ.comp (measurable_fst.comp measurable_snd)).mul (Complex.continuous_im.measurable.comp hm)

theorem torusRealTimeFourierTest_measurable {χ : ℝ → ℝ} (hχ : Measurable χ)
    (im : Bool) (k : TorusRealTimeFrequency) : Measurable (torusRealTimeFourierTest (L := L) χ im k) :=
  (torusRealTimeFourierTest_measurable_family hχ im).comp (measurable_const.prodMk measurable_id)

theorem torusRealTimeFourierTest_abs_le {χ : ℝ → ℝ} {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ t, |χ t| ≤ B) (im : Bool) (k : TorusRealTimeFrequency)
    (z : ℝ × (PAMTorus L × PAMTorus L)) : |torusRealTimeFourierTest χ im k z| ≤ B := by
  have hz : |if im then (torusRealTimeCharacter L k z).im
      else (torusRealTimeCharacter L k z).re| ≤ 1 := by
    rw [← torusRealTimeCharacter_norm k z]
    cases im
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  rw [torusRealTimeFourierTest, abs_mul]
  exact (mul_le_mul_of_nonneg_right (hB z.1) (abs_nonneg _)).trans
    (mul_le_of_le_one_right hB₀ hz)

private def spatialFrequencySq (L : ℝ) (k : Grid 8) : ℝ :=
  ∑ j : Fin 8, (gridPoint (2 * Real.pi / L) k j) ^ 2

private theorem spatialFrequencySq_nonneg (L : ℝ) (k : Grid 8) :
    0 ≤ spatialFrequencySq L k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private def realTimeDecay (τ : ℝ) : ℝ := (1 + τ ^ 2) ^ (-1 : ℝ)

private def torusEndpointDecay (L : ℝ) (k : Grid 8) : ℝ :=
  (1 + spatialFrequencySq L k) ^ (-6 : ℝ)

/-- The square-root multiplier of the time-continuous (H^{-7}) norm. -/
def torusRealTimeH7Weight (L : ℝ) (k : TorusRealTimeFrequency) : ℝ :=
  Real.sqrt ((1 + k.1 ^ 2 + spatialFrequencySq L k.2) ^ (-7 : ℝ))

theorem torusRealTimeH7Weight_continuous (L : ℝ) : Continuous (torusRealTimeH7Weight L) := by
  have hsp : Continuous (fun k : TorusRealTimeFrequency ↦ spatialFrequencySq L k.2) :=
    (continuous_of_discreteTopology : Continuous (spatialFrequencySq L)).comp continuous_snd
  have hBase : Continuous (fun k : TorusRealTimeFrequency ↦ 1 + k.1 ^ 2 + spatialFrequencySq L k.2) :=
    (continuous_const.add (continuous_fst.pow 2)).add hsp
  exact Real.continuous_sqrt.comp (hBase.rpow_const (fun k ↦ Or.inl (by
    have := spatialFrequencySq_nonneg L k.2
    positivity)))

theorem torusRealTimeH7Weight_abs_le_one (L : ℝ) (k : TorusRealTimeFrequency) :
    |torusRealTimeH7Weight L k| ≤ 1 := by
  rw [torusRealTimeH7Weight, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h : 1 ≤ 1 + k.1 ^ 2 + spatialFrequencySq L k.2 := by
    linarith only [sq_nonneg k.1, spatialFrequencySq_nonneg L k.2]
  apply (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
  simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
    (by norm_num : (0 : ℝ) < 1) h (by norm_num : (-7 : ℝ) ≤ 0)

theorem torusRealTimeH7Weight_sq (L : ℝ) (k : TorusRealTimeFrequency) :
    torusRealTimeH7Weight L k ^ 2 =
      (1 + k.1 ^ 2 + ∑ j : Fin 8, (gridPoint (2*Real.pi/L) k.2 j) ^ 2) ^ (-7 : ℝ) := by
  rw [torusRealTimeH7Weight, Real.sq_sqrt (Real.rpow_nonneg (by
    have := spatialFrequencySq_nonneg L k.2
    positivity) _)]
  rfl

private theorem realTimeDecay_integrable : Integrable realTimeDecay := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) (r := 2) (by norm_num)
  simpa only [realTimeDecay, Real.norm_eq_abs, sq_abs, show (-(2 : ℝ) / 2) = -1 by norm_num] using h

private theorem torusEndpointDecay_sum_lt_top {L : ℝ} (hL : 1 ≤ L) :
    (∑' k : Grid 8, ENNReal.ofReal (torusEndpointDecay L k)) < ∞ := by
  obtain ⟨C, hC, hsum⟩ := normalized_period_lattice (n := 8) (s := 12) (by norm_num)
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have h₀ : ENNReal.ofReal (L⁻¹ ^ (8 : ℕ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h := hsum L hL (0 : Coordinates 8)
  simp only [Pi.zero_apply, sub_zero, show (-(12 : ℝ) / 2) = -6 by norm_num] at h
  exact lt_top_iff_ne_top.mpr fun htop ↦ by
    change (∑' k : Grid 8, ENNReal.ofReal ((1 +
      ∑ j : Fin 8, (gridPoint (2 * Real.pi / L) k j) ^ 2) ^ (-6 : ℝ))) = ∞ at htop
    rw [htop, ENNReal.mul_top h₀] at h
    exact (not_le_of_gt hC) h

theorem torusRealTimeH7Weight_measurable (L : ℝ) :
    Measurable (torusRealTimeH7Weight L) := by
  have hs : Measurable (fun k : TorusRealTimeFrequency ↦ spatialFrequencySq L k.2) :=
    (measurable_of_countable (spatialFrequencySq L)).comp measurable_snd
  unfold torusRealTimeH7Weight
  fun_prop

private theorem torusRealTimeH7Weight_sq_majorant (L : ℝ) (k : TorusRealTimeFrequency) :
    torusRealTimeH7Weight L k ^ 2 ≤ realTimeDecay k.1 * torusEndpointDecay L k.2 := by
  let base : ℝ := 1 + k.1 ^ 2 + spatialFrequencySq L k.2
  have hsp := spatialFrequencySq_nonneg L k.2
  have hb : 0 < base := by dsimp [base]; positivity
  rw [torusRealTimeH7Weight, Real.sq_sqrt (Real.rpow_nonneg hb.le _)]
  change base ^ (-7 : ℝ) ≤ realTimeDecay k.1 * torusEndpointDecay L k.2
  rw [show (-7 : ℝ) = -1 + -6 by norm_num, Real.rpow_add hb, realTimeDecay, torusEndpointDecay]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_right hsp) (by norm_num))
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp [base]; linarith [sq_nonneg k.1])
      (by norm_num))
    (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg (by positivity) _)

theorem torusRealTimeH7Weight_sq_integrable {L : ℝ} (hL : 1 ≤ L) :
    Integrable (fun k ↦ torusRealTimeH7Weight L k ^ 2) torusRealTimeFrequencyMeasure := by
  refine ⟨((torusRealTimeH7Weight_measurable L).pow_const 2).aestronglyMeasurable, ?_⟩
  change (∫⁻ k, ‖torusRealTimeH7Weight L k ^ 2‖ₑ ∂torusRealTimeFrequencyMeasure) < ∞
  have ht : Measurable (fun τ ↦ ENNReal.ofReal (realTimeDecay τ)) := by unfold realTimeDecay; fun_prop
  have hs : Measurable (fun k ↦ ENNReal.ofReal (torusEndpointDecay L k)) := measurable_of_countable _
  have htI : (∫⁻ τ, ENNReal.ofReal (realTimeDecay τ)) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal realTimeDecay_integrable
      (Eventually.of_forall fun τ ↦ Real.rpow_nonneg (by positivity) _)]
    exact ENNReal.ofReal_lt_top
  have hsI : (∫⁻ k, ENNReal.ofReal (torusEndpointDecay L k) ∂Measure.count) < ∞ := by
    rw [lintegral_count]
    exact torusEndpointDecay_sum_lt_top hL
  calc
    _ ≤ ∫⁻ k, ENNReal.ofReal (realTimeDecay k.1) * ENNReal.ofReal (torusEndpointDecay L k.2)
        ∂torusRealTimeFrequencyMeasure := by
      apply lintegral_mono
      intro k
      change ‖torusRealTimeH7Weight L k ^ 2‖ₑ ≤
        ENNReal.ofReal (realTimeDecay k.1) * ENNReal.ofReal (torusEndpointDecay L k.2)
      rw [Real.enorm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul
        (show 0 ≤ realTimeDecay k.1 from Real.rpow_nonneg (by positivity) _)]
      exact ENNReal.ofReal_le_ofReal (torusRealTimeH7Weight_sq_majorant L k)
    _ < ∞ := by
      rw [torusRealTimeFrequencyMeasure, lintegral_prod_mul ht.aemeasurable hs.aemeasurable]
      exact ENNReal.mul_lt_top htI hsI

abbrev TorusRealTimeH7Part := Lp ℝ 2 torusRealTimeFrequencyMeasure

instance : MeasurableSpace TorusRealTimeH7Part := borel TorusRealTimeH7Part
instance : BorelSpace TorusRealTimeH7Part := ⟨rfl⟩

section CutoffGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
variable {β T B : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B)
variable {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ t, |χ t| ≤ B)

include hβ hT hB₀ hχ hB in
theorem torusRealTimeFourierResponse_memLp (im : Bool) (k : TorusRealTimeFrequency) :
    MemLp (testedTorusHeatResponse β T (torusRealTimeFourierTest (L := L) χ im k)) 2 volume :=
  MemLp.of_bound
    (testedTorusHeatResponse_measurable (torusRealTimeFourierTest_measurable hχ im k)).aestronglyMeasurable
      (T * (T * B)) (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using testedTorusHeatResponse_abs_le hβ hT hB₀
          (torusRealTimeFourierTest_abs_le hB₀ hB im k) x)

/-- A tested Fourier coordinate of the fixed-torus Gaussian cutoff at a
continuous angular time frequency. -/
def torusRealTimeGaussianFourierPart (im : Bool) (k : TorusRealTimeFrequency) : Ω → ℝ :=
  testedTorusGaussian W hβ hT hB₀ (torusRealTimeFourierTest_measurable hχ im k)
    (torusRealTimeFourierTest_abs_le hB₀ hB im k)

theorem torusRealTimeGaussianFourierPart_lintegral_sq_le (im : Bool) (k : TorusRealTimeFrequency) :
    (∫⁻ ω, ENNReal.ofReal (torusRealTimeGaussianFourierPart W hβ hT hB₀ hχ hB im k ω ^ 2) ∂P) ≤
      ENNReal.ofReal (L ^ 4 * (T * (T * B)) ^ 2) := by
  have hI : Integrable (fun ω ↦ torusRealTimeGaussianFourierPart W hβ hT hB₀ hχ hB im k ω ^ 2) P := by
    unfold torusRealTimeGaussianFourierPart testedTorusGaussian
    simpa [sq_abs] using W.integrable_even_abs
      (testedTorusHeatLp hβ hT hB₀ (torusRealTimeFourierTest_measurable hχ im k)
        (torusRealTimeFourierTest_abs_le hB₀ hB im k)) 1
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (testedTorusGaussian_secondMoment_le W hβ hT hB₀
    (torusRealTimeFourierTest_measurable hχ im k) (torusRealTimeFourierTest_abs_le hB₀ hB im k))

variable [SFinite P]

private theorem exists_torusRealTimeH7Part (hL : 1 ≤ L) (im : Bool) :
    ∃ (Z : TorusRealTimeFrequency × Ω → ℝ) (G : Ω → TorusRealTimeH7Part),
      Measurable Z ∧ Measurable G ∧
      (∀ k, (fun ω ↦ Z (k, ω)) =ᵐ[P] torusRealTimeGaussianFourierPart W hβ hT hB₀ hχ hB im k) ∧
      ∀ᵐ ω ∂P, (⇑(G ω)) =ᵐ[torusRealTimeFrequencyMeasure] fun k ↦ torusRealTimeH7Weight L k * Z (k, ω) := by
  exact W.exists_weightedL2_kernel (η := torusRealTimeFrequencyMeasure)
    (F := fun z ↦ testedTorusHeatResponse β T (torusRealTimeFourierTest χ im z.1) z.2)
    (testedTorusHeatResponse_measurable_family (torusRealTimeFourierTest_measurable_family hχ im))
    (torusRealTimeFourierResponse_memLp hβ hT hB₀ hχ hB im)
    ENNReal.ofReal_lt_top
    (torusRealTimeGaussianFourierPart_lintegral_sq_le W hβ hT hB₀ hχ hB im)
    (torusRealTimeH7Weight_measurable L) (torusRealTimeH7Weight_sq_integrable hL)

/-- The actual fixed-torus cutoff Gaussian in the continuous-time Fourier
realization of (H^{-7}(mathbb R	imes(mathbb T_L^4)^2)). The real and
imaginary parts share the input white noise and the same cutoff. -/
theorem exists_torusRealTimeH7 (hL : 1 ≤ L) :
    ∃ (Z : Bool → TorusRealTimeFrequency × Ω → ℝ) (G : Ω → Bool → TorusRealTimeH7Part),
      (∀ im, Measurable (Z im)) ∧ Measurable G ∧
      (∀ im k, (fun ω ↦ Z im (k, ω)) =ᵐ[P] torusRealTimeGaussianFourierPart W hβ hT hB₀ hχ hB im k) ∧
      ∀ᵐ ω ∂P, ∀ im, (⇑(G ω im)) =ᵐ[torusRealTimeFrequencyMeasure]
        fun k ↦ torusRealTimeH7Weight L k * Z im (k, ω) := by
  choose Z G hZ hG hZe hGe using exists_torusRealTimeH7Part W hβ hT hB₀ hχ hB hL
  refine ⟨Z, fun ω im ↦ G im ω, hZ, measurable_pi_lambda _ hG, hZe, ?_⟩
  filter_upwards [hGe false, hGe true] with ω h₀ h₁
  intro im
  cases im
  · exact h₀
  · exact h₁

end CutoffGaussian

end PAM4D
