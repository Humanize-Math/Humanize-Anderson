import PAM4D.WholeGaussianKernel
import PAM4D.WholeGaussianVersion
import PAM4D.Sobolev

/-!
# Joint testing of the whole-space Gaussian heat kernel
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

private theorem heat_measurable_comp {J : Type*} [MeasurableSpace J]
    {t : J → ℝ} {a : J → Coordinates 4} (ht : Measurable t) (ha : Measurable a) :
    Measurable (fun z ↦ wholeMassiveHeat (t z) (a z)) := by
  change Measurable ((fun z : ℝ × Coordinates 4 ↦ wholeMassiveHeat z.1 z.2) ∘
    (fun z : J ↦ (t z, a z)))
  exact wholeMassiveHeat_joint_measurable.comp (ht.prodMk ha)

private theorem testedWholeHeatFirst_measurable_family {J D : Type*}
    [MeasurableSpace J] [MeasurableSpace D] {β : ℝ} {φ : D → WholeKernelTest}
    (hφ : Measurable (Function.uncurry φ)) {d : J → D} (hd : Measurable d)
    {t s : J → ℝ} (ht : Measurable t) (hs : Measurable s)
    {a x : J → Coordinates 4} (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun j ↦ testedWholeHeatFirst β (φ (d j)) (t j) (s j) (a j) (x j)) := by
  have hheat : Measurable (fun z : J × Coordinates 4 ↦ wholeMassiveHeat
      (β * s z.1) (a z.1 - z.2)) :=
    heat_measurable_comp (measurable_const.mul (hs.comp measurable_fst))
      ((ha.comp measurable_fst).sub measurable_snd)
  have htest : Measurable (fun z : J × Coordinates 4 ↦ φ (d z.1) (t z.1, (x z.1, z.2))) :=
    hφ.comp ((hd.comp measurable_fst).prodMk ((ht.comp measurable_fst).prodMk
      ((hx.comp measurable_fst).prodMk measurable_snd)))
  exact ((hheat.mul htest).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Coordinates 4)))).measurable

private theorem testedWholeHeatSpatial_measurable_family {J D : Type*}
    [MeasurableSpace J] [MeasurableSpace D] {β : ℝ} {φ : D → WholeKernelTest}
    (hφ : Measurable (Function.uncurry φ)) {d : J → D} (hd : Measurable d)
    {t s : J → ℝ} (ht : Measurable t) (hs : Measurable s)
    {a : J → Coordinates 4} (ha : Measurable a) :
    Measurable (fun j ↦ testedWholeHeatSpatial β (φ (d j)) (t j) (s j) (a j)) := by
  have hheat : Measurable (fun z : J × Coordinates 4 ↦ wholeMassiveHeat
      (β * (t z.1 - s z.1)) (z.2 - a z.1)) :=
    heat_measurable_comp (measurable_const.mul ((ht.sub hs).comp measurable_fst))
      (measurable_snd.sub (ha.comp measurable_fst))
  have hfirst : Measurable (fun z : J × Coordinates 4 ↦
      testedWholeHeatFirst β (φ (d z.1)) (t z.1) (s z.1) (a z.1) z.2) :=
    testedWholeHeatFirst_measurable_family hφ (hd.comp measurable_fst)
      (ht.comp measurable_fst) (hs.comp measurable_fst) (ha.comp measurable_fst) measurable_snd
  exact ((hheat.mul hfirst).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Coordinates 4)))).measurable

private theorem testedWholeHeatInner_measurable_family {J D : Type*}
    [MeasurableSpace J] [MeasurableSpace D] {β : ℝ} {φ : D → WholeKernelTest}
    (hφ : Measurable (Function.uncurry φ)) {d : J → D} (hd : Measurable d)
    {t : J → ℝ} (ht : Measurable t) {a : J → Coordinates 4} (ha : Measurable a) :
    Measurable (fun z ↦ ∫ s in Ioo (0 : ℝ) (t z),
      testedWholeHeatSpatial β (φ (d z)) (t z) s (a z)) := by
  classical
  have hset : MeasurableSet {z : J × ℝ | (0 : ℝ) < z.2 ∧ z.2 < t z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (ht.comp measurable_fst))
  have hF : Measurable (fun z : J × ℝ ↦
      if 0 < z.2 ∧ z.2 < t z.1
      then testedWholeHeatSpatial β (φ (d z.1)) (t z.1) z.2 (a z.1) else 0) :=
    Measurable.ite hset (testedWholeHeatSpatial_measurable_family hφ (hd.comp measurable_fst)
      (ht.comp measurable_fst) measurable_snd (ha.comp measurable_fst)) measurable_const
  have hm := (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have he (j : J) : (∫ s : ℝ,
      (if 0 < s ∧ s < t j then testedWholeHeatSpatial β (φ (d j)) (t j) s (a j) else 0)) =
      ∫ s in Ioo (0 : ℝ) (t j), testedWholeHeatSpatial β (φ (d j)) (t j) s (a j) := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with s
    simp [Set.indicator]
  simpa only [he] using hm

/-- The deterministic Euclidean heat response is measurable jointly in a
jointly measurable family of tests and the noise point. -/
theorem testedWholeHeatResponse_measurable_family {D : Type*} [MeasurableSpace D]
    {β T : ℝ} {φ : D → WholeKernelTest} (hφ : Measurable (Function.uncurry φ)) :
    Measurable (fun z : D × Coordinates 4 ↦ testedWholeHeatResponse β T (φ z.1) z.2) := by
  have hme : Measurable (fun z : (D × Coordinates 4) × ℝ ↦ ∫ s in Ioo (0 : ℝ) z.2,
      testedWholeHeatSpatial β (φ z.1.1) z.2 s z.1.2) :=
    testedWholeHeatInner_measurable_family hφ (measurable_fst.comp measurable_fst)
      measurable_snd (measurable_snd.comp measurable_fst)
  exact (hme.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioo 0 T))).measurable

section GaussianEnergy

variable {Ω D X : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace X]
variable {P : Measure Ω} [SFinite P] {η : Measure D} [SFinite η] [MeasureTheory.IsSeparable η]
variable {ρ : Measure X} [SFinite ρ] [MeasureTheory.IsSeparable ρ]

local instance : MeasurableSpace (Lp ℝ 2 η) := borel (Lp ℝ 2 η)

/-- A square-integrable frequency weight and a uniform second moment
produce a measurable weighted L² random function of the parameter. -/
theorem WhiteNoiseLaw.exists_weightedL2_kernel (W : WhiteNoiseLaw ρ P)
    {F : D × X → ℝ} (hF : Measurable F) (h : ∀ d, MemLp (fun x ↦ F (d, x)) 2 ρ)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hM : ∀ d, (∫⁻ ω, ENNReal.ofReal
      ((W.evaluate ((h d).toLp (fun x ↦ F (d, x))) ω) ^ 2) ∂P) ≤ C)
    {w : D → ℝ} (hw : Measurable w) (hwi : Integrable (fun d ↦ w d ^ 2) η) :
    ∃ (Z : D × Ω → ℝ) (G : Ω → Lp ℝ 2 η),
      Measurable Z ∧ Measurable G ∧
      (∀ d, (fun ω ↦ Z (d, ω)) =ᵐ[P] W.evaluate ((h d).toLp (fun x ↦ F (d, x)))) ∧
      ∀ᵐ ω ∂P, (⇑(G ω)) =ᵐ[η] fun d ↦ w d * Z (d, ω) := by
  obtain ⟨Z, hZ, hZe⟩ := W.exists_jointEvaluation_kernel hF h
  let R (z : Ω × D) := w z.2 * Z (z.2, z.1)
  have hR : Measurable R := (hw.comp measurable_snd).mul (hZ.comp measurable_swap)
  let E (ω : Ω) : ℝ≥0∞ := ∫⁻ d, ENNReal.ofReal (R (ω, d) ^ 2) ∂η
  have hE : Measurable E := ((hR.pow_const 2).ennreal_ofReal).lintegral_prod_right' (ν := η)
  have hfin : (∫⁻ ω, E ω ∂P) < ∞ := by
    change (∫⁻ ω, ∫⁻ d, ENNReal.ofReal (R (ω, d) ^ 2) ∂η ∂P) < ∞
    rw [lintegral_lintegral_swap (μ := P) (ν := η)
      (f := fun ω d ↦ ENNReal.ofReal (R (ω, d) ^ 2)) (hR.pow_const 2).ennreal_ofReal.aemeasurable]
    have hb (d : D) : (∫⁻ ω, ENNReal.ofReal (R (ω, d) ^ 2) ∂P) ≤
        C * ENNReal.ofReal (w d ^ 2) := by
      have he (ω : Ω) : ENNReal.ofReal (R (ω, d) ^ 2) =
          ENNReal.ofReal (w d ^ 2) * ENNReal.ofReal (Z (d, ω) ^ 2) := by
        change ENNReal.ofReal ((w d * Z (d, ω)) ^ 2) = _
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      simp_rw [he]
      have hm : Measurable (fun ω : Ω ↦ ENNReal.ofReal (Z (d, ω) ^ 2)) :=
        ((hZ.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal
      rw [lintegral_const_mul _ hm]
      rw [mul_comm C]
      refine mul_le_mul' le_rfl ?_
      apply le_trans (le_of_eq ?_) (hM d)
      apply lintegral_congr_ae
      exact (hZe d).mono fun ω hω ↦ by
        change ENNReal.ofReal (Z (d, ω) ^ 2) = _
        exact congrArg (fun z : ℝ ↦ ENNReal.ofReal (z ^ 2)) hω
    refine (lintegral_mono hb).trans_lt ?_
    rw [lintegral_const_mul _ (hw.pow_const 2).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall fun d ↦ sq_nonneg (w d))]
    exact ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top
  classical
  let Q (z : Ω × D) := if E z.1 < ∞ then R z else 0
  have hQ : Measurable Q := Measurable.ite
    (measurableSet_lt (hE.comp measurable_fst) measurable_const) hR measurable_const
  have hq (ω : Ω) : MemLp (fun d ↦ Q (ω, d)) 2 η := by
    have hp : Measurable (fun d : D ↦ (ω, d)) := measurable_const.prodMk measurable_id
    have hm := hQ.comp hp
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    change Integrable (fun d ↦ Q (ω, d) ^ 2) η
    by_cases hω : E ω < ∞
    · have hEq (d : D) : Q (ω, d) = R (ω, d) := if_pos hω
      simp_rw [hEq]
      refine ⟨((hR.comp hp).pow_const 2).aestronglyMeasurable, ?_⟩
      simpa only [HasFiniteIntegral, Real.enorm_of_nonneg (sq_nonneg _)] using hω
    · simp [Q, hω]
  refine ⟨Z, (fun ω ↦ (hq ω).toLp (fun d ↦ Q (ω, d))), hZ,
    measurable_realL2_of_kernel hQ hq, hZe, ?_⟩
  filter_upwards [ae_lt_top hE hfin.ne] with ω hω
  exact (MemLp.coeFn_toLp (hq ω)).mono fun d hd ↦ hd.trans (if_pos hω)

end GaussianEnergy

abbrev WholeFrequency9 := EuclideanSpace ℝ (Fin 9)

private def wholeFourierPhase (ξ : WholeFrequency9)
    (z : ℝ × (Coordinates 4 × Coordinates 4)) : ℝ :=
  2 * Real.pi * (ξ 0 * z.1 +
    (∑ j : Fin 4, ξ ((Fin.castAdd 4 j).succ) * z.2.1 j) +
    ∑ j : Fin 4, ξ ((Fin.natAdd 4 j).succ) * z.2.2 j)

private theorem wholeFourierPhase_measurable :
    Measurable (Function.uncurry wholeFourierPhase) := by
  have hξ (i : Fin 9) : Continuous (fun ξ : WholeFrequency9 ↦ ξ i) :=
    (continuous_apply i).comp (PiLp.continuous_equiv 2 _)
  unfold wholeFourierPhase Function.uncurry
  fun_prop

/-- Real or imaginary part of the continuous Fourier test, with both
spatial weights and the time cutoff in physical coordinates. -/
def wholeGaussianFourierTest (a p : ℝ) (χ : ℝ → ℝ) (im : Bool)
    (ξ : WholeFrequency9) : WholeKernelTest := fun z ↦
  wholeGaussianWeight a p z.2.1 * wholeGaussianWeight a p z.2.2 *
    (χ z.1 * if im then -Real.sin (wholeFourierPhase ξ z) else Real.cos (wholeFourierPhase ξ z))

private theorem wholeUnweightedFourierTest_measurable (χ : ℝ → ℝ) (hχ : Measurable χ) (im : Bool) :
    Measurable (fun z : WholeFrequency9 × (ℝ × (Coordinates 4 × Coordinates 4)) ↦
      χ z.2.1 * if im then -Real.sin (wholeFourierPhase z.1 z.2)
        else Real.cos (wholeFourierPhase z.1 z.2)) := by
  have hcut : Measurable (fun z : WholeFrequency9 × (ℝ × (Coordinates 4 × Coordinates 4)) ↦
      χ z.2.1) :=
    hχ.comp (measurable_fst.comp measurable_snd)
  cases im
  · exact hcut.mul (wholeFourierPhase_measurable.cos)
  · exact hcut.mul (wholeFourierPhase_measurable.sin.neg)

theorem wholeGaussianFourierTest_measurable (a : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (im : Bool) :
    Measurable (Function.uncurry (wholeGaussianFourierTest a p χ im)) :=
  (((wholeGaussianWeight_measurable a hp).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul
    ((wholeGaussianWeight_measurable a hp).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).mul
      (wholeUnweightedFourierTest_measurable χ hχ im)

private theorem abs_wholeUnweightedFourierTest_le {χ : ℝ → ℝ} {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ t, |χ t| ≤ B) (im : Bool) (ξ : WholeFrequency9)
    (z : ℝ × (Coordinates 4 × Coordinates 4)) :
    |χ z.1 * if im then -Real.sin (wholeFourierPhase ξ z) else Real.cos (wholeFourierPhase ξ z)| ≤ B := by
  have htrig : |if im then -Real.sin (wholeFourierPhase ξ z) else Real.cos (wholeFourierPhase ξ z)| ≤ 1 := by
    cases im
    · exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    · simpa only [if_true, abs_neg] using
        abs_le.mpr ⟨Real.neg_one_le_sin (wholeFourierPhase ξ z), Real.sin_le_one _⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hB z.1) (abs_nonneg _)).trans (mul_le_of_le_one_right hB₀ htrig)

private theorem wholeGaussianFourierTest_envelope {a p B : ℝ} (ha : 0 < a) {χ : ℝ → ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ t, |χ t| ≤ B) (im : Bool) (ξ : WholeFrequency9)
    (t : ℝ) (x y : Coordinates 4) :
    |wholeGaussianFourierTest a p χ im ξ (t, (x, y))| ≤ B * wholeGaussianWeight a p x := by
  unfold wholeGaussianFourierTest
  rw [abs_mul, abs_mul, abs_of_nonneg (wholeGaussianWeight_nonneg _ _ _),
    abs_of_nonneg (wholeGaussianWeight_nonneg _ _ _), mul_assoc, mul_comm B]
  apply mul_le_mul_of_nonneg_left _ (wholeGaussianWeight_nonneg _ _ _)
  exact (mul_le_mul_of_nonneg_left (abs_wholeUnweightedFourierTest_le hB₀ hB im ξ (t, (x, y)))
    (wholeGaussianWeight_nonneg _ _ _)).trans (mul_le_of_le_one_left hB₀ (wholeGaussianWeight_le_one ha.le _ _))

theorem wholeGaussianFourierResponse_memLp {a p β T B : ℝ} (ha : 0 < a) (hp : 1 ≤ p)
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hB : ∀ t, |χ t| ≤ B) (im : Bool) (ξ : WholeFrequency9) :
    MemLp (testedWholeHeatResponse β T (wholeGaussianFourierTest a p χ im ξ)) 2 volume :=
  testedWholeHeatResponse_weighted_memLp hβ hT hB₀ ha hp
    ((wholeUnweightedFourierTest_measurable χ hχ im).comp (measurable_const.prodMk measurable_id))
    (abs_wholeUnweightedFourierTest_le hB₀ hB im ξ)

theorem wholeGaussianFourierResponse_lintegral_sq_bound {a p β T B : ℝ} (ha : 0 < a) (hp : 1 ≤ p)
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) {χ : ℝ → ℝ} (hB : ∀ t, |χ t| ≤ B)
    (im : Bool) (ξ : WholeFrequency9) :
    (∫⁻ x, ENNReal.ofReal (testedWholeHeatResponse β T (wholeGaussianFourierTest a p χ im ξ) x ^ 2)) ≤
      ENNReal.ofReal (T * (T * B)) * ((ENNReal.ofReal T) ^ 2 *
        ENNReal.ofReal (∫ x, B * wholeGaussianWeight a p x)) := by
  let F := testedWholeHeatResponse β T (wholeGaussianFourierTest a p χ im ξ)
  have hB' (z : ℝ × (Coordinates 4 × Coordinates 4)) :
      |wholeGaussianFourierTest a p χ im ξ z| ≤ B :=
    (wholeGaussianFourierTest_envelope ha hB₀ hB im ξ z.1 z.2.1 z.2.2).trans
      (mul_le_of_le_one_right hB₀ (wholeGaussianWeight_le_one ha.le _ _))
  have henv := testedWholeHeatResponse_lintegral_enorm_le_of_envelope (T := T) hβ
    ((wholeGaussianWeight_measurable a (zero_le_one.trans hp)).const_mul B)
    (fun x ↦ mul_nonneg hB₀ (wholeGaussianWeight_nonneg _ _ x))
    (wholeGaussianFourierTest_envelope ha hB₀ hB im ξ)
  rw [← ofReal_integral_eq_lintegral_ofReal ((wholeGaussianWeight_integrable ha hp).const_mul B)
    (Eventually.of_forall fun x ↦ mul_nonneg hB₀ (wholeGaussianWeight_nonneg _ _ x))] at henv
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (T * (T * B)) * ‖F x‖ₑ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (F x ^ 2) ≤ ENNReal.ofReal (T * (T * B)) * ‖F x‖ₑ
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), ← sq_abs (F x), pow_two]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (testedWholeHeatResponse_abs_le hβ hT hB₀ hB' x) (abs_nonneg _))
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl henv

/-- The square-root Fourier weight for the standard negative Sobolev norm. -/
def wholeGaussianH7Weight (ξ : WholeFrequency9) : ℝ :=
  Real.sqrt (negativeSobolevWeight 7 ξ)

theorem wholeGaussianH7Weight_measurable : Measurable wholeGaussianH7Weight := by
  unfold wholeGaussianH7Weight negativeSobolevWeight
  fun_prop

theorem wholeGaussianH7Weight_sq_integrable :
    Integrable (fun ξ ↦ wholeGaussianH7Weight ξ ^ 2) := by
  have hrank : Module.finrank ℝ WholeFrequency9 = 9 := finrank_euclideanSpace_fin
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure WholeFrequency9))
    (r := 14) (by rw [hrank]; norm_num)
  have he (ξ : WholeFrequency9) : wholeGaussianH7Weight ξ ^ 2 =
      (1 + ‖ξ‖ ^ 2) ^ (-(14 : ℝ) / 2) := by
    rw [wholeGaussianH7Weight, Real.sq_sqrt (by unfold negativeSobolevWeight; positivity)]
    norm_num [negativeSobolevWeight]
  simpa only [he] using h

abbrev WholeGaussianH7Part := Lp ℝ 2 (volume : Measure WholeFrequency9)

instance : MeasurableSpace WholeGaussianH7Part := borel WholeGaussianH7Part
instance : BorelSpace WholeGaussianH7Part := ⟨rfl⟩

section WeightedField

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
variable (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
variable {a p β T B : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hβ : 0 < β) (hT : 0 ≤ T)
variable (hB₀ : 0 ≤ B) {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ t, |χ t| ≤ B)

/-- Every fixed-frequency coefficient is the evaluation of the same
white-noise law used in the tested Euclidean heat limit. -/
def wholeGaussianFourierPart (im : Bool) (ξ : WholeFrequency9) : Ω → ℝ :=
  W.evaluate ((wholeGaussianFourierResponse_memLp ha hp hβ hT hB₀ hχ hB im ξ).toLp _)

omit [SFinite P] in
private theorem wholeGaussianFourierPart_lintegral_sq_le (im : Bool) (ξ : WholeFrequency9) :
    (∫⁻ ω, ENNReal.ofReal (wholeGaussianFourierPart W ha hp hβ hT hB₀ hχ hB im ξ ω ^ 2) ∂P) ≤
      ENNReal.ofReal (T * (T * B)) * ((ENNReal.ofReal T) ^ 2 *
        ENNReal.ofReal (∫ x, B * wholeGaussianWeight a p x)) := by
  let F := testedWholeHeatResponse β T (wholeGaussianFourierTest a p χ im ξ)
  have hm := wholeGaussianFourierResponse_memLp ha hp hβ hT hB₀ hχ hB im ξ
  let u := hm.toLp F
  have hI : Integrable (fun x ↦ F x ^ 2) := (memLp_two_iff_integrable_sq hm.1).mp hm
  have hu : Integrable (fun ω ↦ W.evaluate u ω ^ 2) P := by
    simpa [sq_abs] using W.integrable_even_abs u 1
  have he : (∫ ω, W.evaluate u ω ^ 2 ∂P) = ∫ x, F x ^ 2 := by
    conv_lhs => simp only [pow_two]
    rw [W.integral_noise_product, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (f := F) hm] with x hx
    rw [show (u : Coordinates 4 → ℝ) x = F x from hx, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs]
  change (∫⁻ ω, ENNReal.ofReal (W.evaluate u ω ^ 2) ∂P) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall fun ω ↦ sq_nonneg (W.evaluate u ω)),
    he, ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x ↦ sq_nonneg (F x))]
  exact wholeGaussianFourierResponse_lintegral_sq_bound ha hp hβ hT hB₀ hB im ξ

private theorem exists_wholeGaussianH7Part (im : Bool) :
    ∃ (Z : WholeFrequency9 × Ω → ℝ) (G : Ω → WholeGaussianH7Part),
      Measurable Z ∧ Measurable G ∧
      (∀ ξ, (fun ω ↦ Z (ξ, ω)) =ᵐ[P] wholeGaussianFourierPart W ha hp hβ hT hB₀ hχ hB im ξ) ∧
      ∀ᵐ ω ∂P, (⇑(G ω)) =ᵐ[volume] fun ξ ↦ wholeGaussianH7Weight ξ * Z (ξ, ω) := by
  have hC : ENNReal.ofReal (T * (T * B)) * ((ENNReal.ofReal T) ^ 2 *
      ENNReal.ofReal (∫ x, B * wholeGaussianWeight a p x)) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
  exact W.exists_weightedL2_kernel (η := (volume : Measure WholeFrequency9))
    (F := fun z ↦ testedWholeHeatResponse β T (wholeGaussianFourierTest a p χ im z.1) z.2)
    (testedWholeHeatResponse_measurable_family (wholeGaussianFourierTest_measurable a (zero_le_one.trans hp) hχ im))
    (wholeGaussianFourierResponse_memLp ha hp hβ hT hB₀ hχ hB im)
    hC (wholeGaussianFourierPart_lintegral_sq_le W ha hp hβ hT hB₀ hχ hB im)
    wholeGaussianH7Weight_measurable wholeGaussianH7Weight_sq_integrable

/-- The whole-space doubly weighted Gaussian heat kernel has a measurable
continuous-frequency Fourier realization of `H⁻⁷(ℝ⁹)`. The two entries
are its real and imaginary parts. All coefficients use one white-noise law. -/
theorem exists_wholeGaussianH7 :
    ∃ (Z : Bool → WholeFrequency9 × Ω → ℝ) (G : Ω → Bool → WholeGaussianH7Part),
      (∀ im, Measurable (Z im)) ∧ Measurable G ∧
      (∀ im ξ, (fun ω ↦ Z im (ξ, ω)) =ᵐ[P] wholeGaussianFourierPart W ha hp hβ hT hB₀ hχ hB im ξ) ∧
      ∀ᵐ ω ∂P, ∀ im, (⇑(G ω im)) =ᵐ[volume] fun ξ ↦ wholeGaussianH7Weight ξ * Z im (ξ, ω) := by
  choose Z G hZ hG hZe hGe using exists_wholeGaussianH7Part W ha hp hβ hT hB₀ hχ hB
  refine ⟨Z, fun ω im ↦ G im ω, hZ, measurable_pi_lambda _ hG, hZe, ?_⟩
  filter_upwards [hGe false, hGe true] with ω h₀ h₁
  intro im
  cases im
  · exact h₀
  · exact h₁

end WeightedField

end PAM4D
