import PAM4D.GaussianKernel

/-!
# The tested Gaussian heat kernel on Euclidean space

A compactly supported output test supplies the global integrability that
finite Haar mass supplies on a torus.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

abbrev WholeKernelTest := ℝ × (Coordinates 4 × Coordinates 4) → ℝ

/-- The massive Euclidean heat kernel in the manuscript's Brownian convention. -/
def wholeMassiveHeat (t : ℝ) (x : Coordinates 4) : ℝ :=
  if 0 < t then Real.exp (-t) * euclideanHeat4 t x else 0

theorem wholeMassiveHeat_nonneg (t : ℝ) (x : Coordinates 4) : 0 ≤ wholeMassiveHeat t x :=
  by
    unfold wholeMassiveHeat
    split
    · exact mul_nonneg (Real.exp_pos _).le (euclideanHeat4_nonneg _ _)
    · exact le_rfl

theorem wholeMassiveHeat_joint_measurable :
    Measurable (fun z : ℝ × Coordinates 4 ↦ wholeMassiveHeat z.1 z.2) := by
  unfold wholeMassiveHeat
  apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
  unfold euclideanHeat4 squareSum
  fun_prop

theorem wholeMassiveHeat_mass_right {t : ℝ} (ht : 0 < t) (a : Coordinates 4) :
    (∫ x, wholeMassiveHeat t (x - a)) = Real.exp (-t) := by
  rw [integral_sub_right_eq_self (wholeMassiveHeat t) a]
  simp only [wholeMassiveHeat, if_pos ht, integral_const_mul, euclideanHeat4_integral ht, mul_one]

theorem wholeMassiveHeat_mass_left {t : ℝ} (ht : 0 < t) (a : Coordinates 4) :
    (∫ y, wholeMassiveHeat t (a - y)) = Real.exp (-t) := by
  rw [integral_sub_left_eq_self (wholeMassiveHeat t) volume a]
  simp only [wholeMassiveHeat, if_pos ht, integral_const_mul, euclideanHeat4_integral ht, mul_one]

private theorem integrable_wholeMassiveHeat_right {t : ℝ} (ht : 0 < t) (a : Coordinates 4) :
    Integrable (fun x ↦ wholeMassiveHeat t (x - a)) := by
  by_contra h
  have hzero := integral_undef h
  rw [wholeMassiveHeat_mass_right ht a] at hzero
  exact (Real.exp_ne_zero _) hzero

private theorem integrable_wholeMassiveHeat_left {t : ℝ} (ht : 0 < t) (a : Coordinates 4) :
    Integrable (fun y ↦ wholeMassiveHeat t (a - y)) := by
  by_contra h
  have hzero := integral_undef h
  rw [wholeMassiveHeat_mass_left ht a] at hzero
  exact (Real.exp_ne_zero _) hzero

/-- First integrate the input endpoint against the heat kernel from the
noise point. -/
def testedWholeHeatFirst (β : ℝ) (φ : WholeKernelTest) (t s : ℝ) (a x : (Coordinates 4)) : ℝ :=
  ∫ y, wholeMassiveHeat (β * s) (a - y) * φ (t, (x, y))

/-- Integrate the output endpoint against the other heat factor. -/
def testedWholeHeatSpatial (β : ℝ) (φ : WholeKernelTest) (t s : ℝ) (a : (Coordinates 4)) : ℝ :=
  ∫ x, wholeMassiveHeat (β * (t - s)) (x - a) * testedWholeHeatFirst β φ t s a x

/-- The deterministic test `B_β φ` for the Euclidean white noise, with the
positive-time test supported up to `T`. -/
def testedWholeHeatResponse (β T : ℝ) (φ : WholeKernelTest) (a : (Coordinates 4)) : ℝ :=
  ∫ t in Ioo (0 : ℝ) T, ∫ s in Ioo (0 : ℝ) t, testedWholeHeatSpatial β φ t s a

private theorem measurable_wholeMassiveHeat_comp {J : Type*} [MeasurableSpace J]
    {t : J → ℝ} {a : J → (Coordinates 4)} (ht : Measurable t) (ha : Measurable a) :
    Measurable (fun j ↦ wholeMassiveHeat (t j) (a j)) := by
  have hg : Measurable (fun j : J ↦ (t j, a j)) := ht.prodMk ha
  change Measurable ((fun z : ℝ × (Coordinates 4) ↦ wholeMassiveHeat z.1 z.2) ∘
    (fun j : J ↦ (t j, a j)))
  exact Measurable.comp (wholeMassiveHeat_joint_measurable) hg

set_option maxHeartbeats 450000 in
private theorem measurable_testedWholeHeatFirst {J : Type*} [MeasurableSpace J]
    {β : ℝ} {φ : WholeKernelTest} (hφ : Measurable φ)
    {t s : J → ℝ} {a x : J → (Coordinates 4)}
    (ht : Measurable t) (hs : Measurable s) (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun j ↦ testedWholeHeatFirst β φ (t j) (s j) (a j) (x j)) := by
  have htime : Measurable (fun z : J × (Coordinates 4) ↦ β * s z.1) :=
    measurable_const.mul (hs.comp measurable_fst)
  have hₐ : Measurable (fun z : J × (Coordinates 4) ↦ a z.1) := ha.comp measurable_fst
  have hᵧ : Measurable (fun z : J × (Coordinates 4) ↦ z.2) := measurable_snd
  have hloc : Measurable (fun z : J × (Coordinates 4) ↦ a z.1 - z.2) := hₐ.sub hᵧ
  have hheat : Measurable (fun z : J × (Coordinates 4) ↦
      wholeMassiveHeat (β * s z.1) (a z.1 - z.2)) :=
    measurable_wholeMassiveHeat_comp htime hloc
  have htest : Measurable (fun z : J × (Coordinates 4) ↦ φ (t z.1, (x z.1, z.2))) :=
    hφ.comp ((ht.comp measurable_fst).prodMk ((hx.comp measurable_fst).prodMk measurable_snd))
  have hm := StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ((Coordinates 4))))
    (hheat.mul htest).stronglyMeasurable
  simpa only [testedWholeHeatFirst] using hm.measurable

set_option maxHeartbeats 450000 in
private theorem measurable_testedWholeHeatSpatial {J : Type*} [MeasurableSpace J]
    {β : ℝ} {φ : WholeKernelTest} (hφ : Measurable φ) {t s : J → ℝ} {a : J → (Coordinates 4)}
    (ht : Measurable t) (hs : Measurable s) (ha : Measurable a) :
    Measurable (fun j ↦ testedWholeHeatSpatial β φ (t j) (s j) (a j)) := by
  have htime : Measurable (fun z : J × (Coordinates 4) ↦ β * (t z.1 - s z.1)) :=
    measurable_const.mul ((ht.sub hs).comp measurable_fst)
  have hₐ : Measurable (fun z : J × (Coordinates 4) ↦ a z.1) := ha.comp measurable_fst
  have hₓ : Measurable (fun z : J × (Coordinates 4) ↦ z.2) := measurable_snd
  have hloc : Measurable (fun z : J × (Coordinates 4) ↦ z.2 - a z.1) := hₓ.sub hₐ
  have hheat : Measurable (fun z : J × (Coordinates 4) ↦
      wholeMassiveHeat (β * (t z.1 - s z.1)) (z.2 - a z.1)) :=
    measurable_wholeMassiveHeat_comp htime hloc
  have hfirst : Measurable (fun z : J × (Coordinates 4) ↦
      testedWholeHeatFirst β φ (t z.1) (s z.1) (a z.1) z.2) :=
    measurable_testedWholeHeatFirst hφ (ht.comp measurable_fst)
      (hs.comp measurable_fst) (ha.comp measurable_fst) measurable_snd
  have hm := StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ((Coordinates 4))))
    (hheat.mul hfirst).stronglyMeasurable
  simpa only [testedWholeHeatSpatial] using hm.measurable

private theorem measurable_testedWholeHeatInner {J : Type*} [MeasurableSpace J]
    {β : ℝ} {φ : WholeKernelTest} (hφ : Measurable φ) {t : J → ℝ} {a : J → (Coordinates 4)}
    (ht : Measurable t) (ha : Measurable a) :
    Measurable (fun j ↦ ∫ s in Ioo (0 : ℝ) (t j), testedWholeHeatSpatial β φ (t j) s (a j)) := by
  classical
  have hset : MeasurableSet {z : J × ℝ | (0 : ℝ) < z.2 ∧ z.2 < t z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (ht.comp measurable_fst))
  have hF : Measurable (fun z : J × ℝ ↦
      if 0 < z.2 ∧ z.2 < t z.1 then testedWholeHeatSpatial β φ (t z.1) z.2 (a z.1) else 0) :=
    Measurable.ite hset (measurable_testedWholeHeatSpatial hφ (ht.comp measurable_fst)
      measurable_snd (ha.comp measurable_fst)) measurable_const
  have hm := hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have he (j : J) : (∫ s : ℝ,
      (if 0 < s ∧ s < t j then testedWholeHeatSpatial β φ (t j) s (a j) else 0)) =
      ∫ s in Ioo (0 : ℝ) (t j), testedWholeHeatSpatial β φ (t j) s (a j) := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with s
    simp [Set.indicator]
  simpa only [he] using hm.measurable

theorem testedWholeHeatResponse_measurable {β T : ℝ} {φ : WholeKernelTest}
    (hφ : Measurable φ) : Measurable (testedWholeHeatResponse β T φ) := by
  have hme : Measurable (fun z : (Coordinates 4) × ℝ ↦
      ∫ s in Ioo (0 : ℝ) z.2, testedWholeHeatSpatial β φ z.2 s z.1) :=
    measurable_testedWholeHeatInner hφ measurable_snd measurable_fst
  exact (StronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioo 0 T)) hme.stronglyMeasurable).measurable

private theorem testedWholeHeatFirst_abs_le {β B t s : ℝ} {φ : WholeKernelTest}
    (hβ : 0 < β) (hs₀ : 0 < s) (hB₀ : 0 ≤ B) (a x : Coordinates 4)
    (hB : ∀ y, |φ (t, (x, y))| ≤ B) :
    |testedWholeHeatFirst β φ t s a x| ≤ B := by
  have hs : 0 < β * s := mul_pos hβ hs₀
  change ‖∫ y, wholeMassiveHeat (β * s) (a - y) * φ (t, (x, y))‖ ≤ _
  have hI := (integrable_wholeMassiveHeat_left hs a).mul_const B
  have hbound := norm_integral_le_of_norm_le
    (f := fun y : Coordinates 4 ↦ wholeMassiveHeat (β * s) (a - y) * φ (t, (x, y)))
    hI (Eventually.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_of_nonneg (wholeMassiveHeat_nonneg _ _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB y) (wholeMassiveHeat_nonneg _ _))
  rw [integral_mul_const, wholeMassiveHeat_mass_left hs a] at hbound
  exact hbound.trans (mul_le_of_le_one_left hB₀ (Real.exp_le_one_iff.mpr (by linarith)))

private theorem testedWholeHeatSpatial_abs_le {β B t s : ℝ} {φ : WholeKernelTest}
    (hβ : 0 < β) (hs₀ : 0 < s) (hst : s < t) (hB₀ : 0 ≤ B)
    (hB : ∀ z, |φ z| ≤ B) (a : Coordinates 4) :
    |testedWholeHeatSpatial β φ t s a| ≤ B := by
  have hts : 0 < β * (t - s) := mul_pos hβ (sub_pos.mpr hst)
  change ‖∫ x, wholeMassiveHeat (β * (t - s)) (x - a) * testedWholeHeatFirst β φ t s a x‖ ≤ _
  have hI := (integrable_wholeMassiveHeat_right hts a).mul_const B
  have hbound := norm_integral_le_of_norm_le
    (f := fun x : (Coordinates 4) ↦ wholeMassiveHeat (β * (t - s)) (x - a) * testedWholeHeatFirst β φ t s a x)
    hI (Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (wholeMassiveHeat_nonneg _ _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (testedWholeHeatFirst_abs_le hβ hs₀ hB₀ a x
        (fun y ↦ hB (t, (x, y))))
        (wholeMassiveHeat_nonneg _ _))
  rw [integral_mul_const, wholeMassiveHeat_mass_right hts a] at hbound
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
spatial noise point in the whole space. -/
theorem testedWholeHeatResponse_abs_le {β T B : ℝ} {φ : WholeKernelTest}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (hB : ∀ z, |φ z| ≤ B) (a : (Coordinates 4)) :
    |testedWholeHeatResponse β T φ a| ≤ T * (T * B) := by
  apply abs_integral_Ioo_le hT
  intro t ht
  refine (abs_integral_Ioo_le ht.1.le (fun s hs ↦
    testedWholeHeatSpatial_abs_le hβ hs.1 hs.2 hB₀ hB a)).trans ?_
  exact mul_le_mul_of_nonneg_right ht.2.le hB₀

private def wholeHeatEnvelope (β : ℝ) (H : Coordinates 4 → ℝ) (t s : ℝ)
    (a x : Coordinates 4) : ℝ≥0∞ :=
  ENNReal.ofReal (H x) * ENNReal.ofReal (wholeMassiveHeat (β * (t - s)) (x - a))

private theorem wholeHeatEnvelope_measurable {J : Type*} [MeasurableSpace J]
    {β : ℝ} {H : Coordinates 4 → ℝ} {t s : J → ℝ} {a x : J → Coordinates 4} (hH : Measurable H)
    (ht : Measurable t) (hs : Measurable s) (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun j ↦ wholeHeatEnvelope β H (t j) (s j) (a j) (x j)) :=
  (hH.comp hx).ennreal_ofReal.mul
    (measurable_wholeMassiveHeat_comp (measurable_const.mul (ht.sub hs)) (hx.sub ha)).ennreal_ofReal

private theorem testedWholeHeatSpatial_enorm_le {β t s : ℝ} {φ : WholeKernelTest}
    {H : Coordinates 4 → ℝ} (hβ : 0 < β) (hs : 0 < s) (hH₀ : ∀ x, 0 ≤ H x)
    (hH : ∀ t x y, |φ (t, (x, y))| ≤ H x) (a : Coordinates 4) :
    ‖testedWholeHeatSpatial β φ t s a‖ₑ ≤ ∫⁻ x, wholeHeatEnvelope β H t s a x := by
  unfold testedWholeHeatSpatial
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x ↦ ?_)
  rw [wholeHeatEnvelope, Real.enorm_eq_ofReal_abs, abs_mul,
    abs_of_nonneg (wholeMassiveHeat_nonneg _ _), ENNReal.ofReal_mul (wholeMassiveHeat_nonneg _ _),
    mul_comm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (testedWholeHeatFirst_abs_le hβ hs (hH₀ x) a x
    (fun y ↦ hH t x y))) le_rfl

private theorem testedWholeHeatResponse_enorm_le {β T : ℝ} {φ : WholeKernelTest}
    {H : Coordinates 4 → ℝ} (hβ : 0 < β) (hH₀ : ∀ x, 0 ≤ H x)
    (hH : ∀ t x y, |φ (t, (x, y))| ≤ H x) (a : Coordinates 4) :
    ‖testedWholeHeatResponse β T φ a‖ₑ ≤
      ∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ x, wholeHeatEnvelope β H t s a x := by
  unfold testedWholeHeatResponse
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
  calc
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) t, ‖testedWholeHeatSpatial β φ t s a‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ x, wholeHeatEnvelope β H t s a x := by
      apply lintegral_mono_ae
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦ ?_)
      exact testedWholeHeatSpatial_enorm_le hβ hs.1 hH₀ hH a
    _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo le_rfl ht.2.le)

private theorem wholeHeatEnvelope_lintegral_le (β t s : ℝ)
    (H : Coordinates 4 → ℝ) (x : Coordinates 4) :
    (∫⁻ a, wholeHeatEnvelope β H t s a x) ≤ ENNReal.ofReal (H x) := by
  unfold wholeHeatEnvelope
  have hm : Measurable (fun a : Coordinates 4 ↦
      ENNReal.ofReal (wholeMassiveHeat (β * (t - s)) (x - a))) :=
    (measurable_wholeMassiveHeat_comp measurable_const (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [lintegral_const_mul _ hm]
  suffices (∫⁻ a, ENNReal.ofReal (wholeMassiveHeat (β * (t - s)) (x - a))) ≤ 1 by
    simpa only [mul_one] using mul_le_mul' (le_refl (ENNReal.ofReal (H x))) this
  by_cases ht : 0 < β * (t - s)
  · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_wholeMassiveHeat_left ht x)
      (Eventually.of_forall fun a ↦ wholeMassiveHeat_nonneg _ _), wholeMassiveHeat_mass_left ht x]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith))
  · simp [wholeMassiveHeat, ht]

private theorem wholeHeatEnvelope_total_le (β T : ℝ) {H : Coordinates 4 → ℝ} (hH : Measurable H) :
    (∫⁻ a, ∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ x,
        wholeHeatEnvelope β H t s a x) ≤
      (ENNReal.ofReal T) ^ 2 * (∫⁻ x, ENNReal.ofReal (H x)) := by
  let μT := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)
  have ht1 : Measurable (fun z : Coordinates 4 × ℝ ↦
      ∫⁻ s, ∫⁻ x, wholeHeatEnvelope β H z.2 s z.1 x ∂volume ∂μT) := by
    have h : Measurable (fun z : ((Coordinates 4 × ℝ) × ℝ) × Coordinates 4 ↦
        wholeHeatEnvelope β H z.1.1.2 z.1.2 z.1.1.1 z.2) :=
      wholeHeatEnvelope_measurable hH
      (measurable_snd.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst)
      (measurable_fst.comp (measurable_fst.comp measurable_fst)) measurable_snd
    exact (h.lintegral_prod_right' (ν := volume)).lintegral_prod_right' (ν := μT)
  have ht2 (t : ℝ) : Measurable (fun z : Coordinates 4 × ℝ ↦
      ∫⁻ x, wholeHeatEnvelope β H t z.2 z.1 x) := by
    have h : Measurable (fun z : (Coordinates 4 × ℝ) × Coordinates 4 ↦
        wholeHeatEnvelope β H t z.1.2 z.1.1 z.2) :=
      wholeHeatEnvelope_measurable hH measurable_const
        (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst) measurable_snd
    exact h.lintegral_prod_right' (ν := volume)
  have ht3 (t s : ℝ) : Measurable
      (fun z : Coordinates 4 × Coordinates 4 ↦ wholeHeatEnvelope β H t s z.1 z.2) :=
    wholeHeatEnvelope_measurable hH measurable_const measurable_const measurable_fst measurable_snd
  change (∫⁻ a, ∫⁻ t, ∫⁻ s, ∫⁻ x, wholeHeatEnvelope β H t s a x ∂volume ∂μT ∂μT) ≤ _
  rw [lintegral_lintegral_swap (μ := (volume : Measure (Coordinates 4))) (ν := μT)
    (f := fun a t ↦ ∫⁻ s, ∫⁻ x, wholeHeatEnvelope β H t s a x ∂volume ∂μT) ht1.aemeasurable]
  calc
    (∫⁻ t, ∫⁻ a, ∫⁻ s, ∫⁻ x, wholeHeatEnvelope β H t s a x ∂volume ∂μT ∂volume ∂μT) =
        ∫⁻ t, ∫⁻ s, ∫⁻ x, ∫⁻ a, wholeHeatEnvelope β H t s a x ∂volume ∂volume ∂μT ∂μT := by
      apply lintegral_congr
      intro t
      rw [lintegral_lintegral_swap (μ := (volume : Measure (Coordinates 4))) (ν := μT)
        (f := fun a s ↦ ∫⁻ x, wholeHeatEnvelope β H t s a x) (ht2 t).aemeasurable]
      apply lintegral_congr
      intro s
      exact lintegral_lintegral_swap (f := fun a x ↦ wholeHeatEnvelope β H t s a x)
        (ht3 t s).aemeasurable
    _ ≤ ∫⁻ t, ∫⁻ s, ∫⁻ x, ENNReal.ofReal (H x) ∂volume ∂μT ∂μT :=
      lintegral_mono fun t ↦ lintegral_mono fun s ↦ lintegral_mono fun x ↦
        wholeHeatEnvelope_lintegral_le β t s H x
    _ = _ := by
      simp only [lintegral_const, μT, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, pow_two]
      ac_rfl

/-- An integrable output majorant controls the deterministic response in L¹. -/
theorem testedWholeHeatResponse_lintegral_enorm_le_of_envelope {β T : ℝ} {φ : WholeKernelTest}
    {H : Coordinates 4 → ℝ} (hβ : 0 < β) (hm : Measurable H) (hH₀ : ∀ x, 0 ≤ H x)
    (hH : ∀ t x y, |φ (t, (x, y))| ≤ H x) :
    (∫⁻ a, ‖testedWholeHeatResponse β T φ a‖ₑ) ≤
      (ENNReal.ofReal T) ^ 2 * (∫⁻ x, ENNReal.ofReal (H x)) :=
  (lintegral_mono (testedWholeHeatResponse_enorm_le hβ hH₀ hH)).trans
    (wholeHeatEnvelope_total_le β T hm)

/-- In infinite volume, compact support at the output endpoint gives a
global L¹ estimate in the noise point. -/
theorem testedWholeHeatResponse_lintegral_enorm_le {β T B : ℝ} {φ : WholeKernelTest}
    {K : Set (Coordinates 4)} (hK : MeasurableSet K)
    (hβ : 0 < β) (hB₀ : 0 ≤ B)
    (hB : ∀ z, |φ z| ≤ B) (hφK : ∀ t x y, x ∉ K → φ (t, (x, y)) = 0) :
    (∫⁻ a, ‖testedWholeHeatResponse β T φ a‖ₑ) ≤
      (ENNReal.ofReal T) ^ 2 * (ENNReal.ofReal B * volume K) := by
  let H := K.indicator (fun _ ↦ B)
  have hm : Measurable H := measurable_const.indicator hK
  have hH₀ (x : Coordinates 4) : 0 ≤ H x := by
    by_cases hx : x ∈ K <;> simp [H, Set.indicator, hx, hB₀]
  have hH (t : ℝ) (x y : Coordinates 4) : |φ (t, (x, y))| ≤ H x := by
    by_cases hx : x ∈ K
    · simpa [H, Set.indicator, hx] using hB (t, (x, y))
    · simp [H, Set.indicator, hx, hφK t x y hx]
  refine (testedWholeHeatResponse_lintegral_enorm_le_of_envelope hβ hm hH₀ hH).trans_eq ?_
  congr 1
  have hE (x : Coordinates 4) : ENNReal.ofReal (H x) =
      K.indicator (fun _ ↦ ENNReal.ofReal B) x := by
    by_cases hx : x ∈ K <;> simp [H, Set.indicator, hx]
  simp_rw [hE, lintegral_indicator hK, lintegral_const, Measure.restrict_apply_univ]

theorem testedWholeHeatResponse_integrable {β T B : ℝ} {φ : WholeKernelTest}
    {K : Set (Coordinates 4)} (hK : IsCompact K)
    (hβ : 0 < β) (hB₀ : 0 ≤ B) (hφ : Measurable φ)
    (hB : ∀ z, |φ z| ≤ B) (hφK : ∀ t x y, x ∉ K → φ (t, (x, y)) = 0) :
    Integrable (testedWholeHeatResponse β T φ) := by
  refine ⟨(testedWholeHeatResponse_measurable hφ).aestronglyMeasurable, ?_⟩
  exact (testedWholeHeatResponse_lintegral_enorm_le hK.isClosed.measurableSet
    hβ hB₀ hB hφK).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top))

theorem testedWholeHeatResponse_integrable_of_envelope {β T : ℝ} {φ : WholeKernelTest}
    {H : Coordinates 4 → ℝ} (hβ : 0 < β) (hφ : Measurable φ)
    (hm : Measurable H) (hI : Integrable H) (hH₀ : ∀ x, 0 ≤ H x)
    (hH : ∀ t x y, |φ (t, (x, y))| ≤ H x) :
    Integrable (testedWholeHeatResponse β T φ) := by
  refine ⟨(testedWholeHeatResponse_measurable hφ).aestronglyMeasurable, ?_⟩
  have hfin : (∫⁻ x, ENNReal.ofReal (H x)) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hH₀)]
    exact ENNReal.ofReal_lt_top
  exact (testedWholeHeatResponse_lintegral_enorm_le_of_envelope hβ hm hH₀ hH).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hfin)

private theorem testedWholeHeatResponse_memLp_of_integrable {β T B : ℝ} {φ : WholeKernelTest}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (hφ : Measurable φ)
    (hB : ∀ z, |φ z| ≤ B) (hI : Integrable (testedWholeHeatResponse β T φ)) :
    MemLp (testedWholeHeatResponse β T φ) 2 volume := by
  let F := testedWholeHeatResponse β T φ
  have hm : Measurable F := testedWholeHeatResponse_measurable hφ
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine (hI.norm.const_mul (T * (T * B))).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with a
  change ‖F a ^ 2‖ ≤ (T * (T * B)) * ‖F a‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right (testedWholeHeatResponse_abs_le hβ hT hB₀ hB a) (abs_nonneg _)

theorem testedWholeHeatResponse_memLp_of_envelope {β T B : ℝ} {φ : WholeKernelTest}
    {H : Coordinates 4 → ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (hφ : Measurable φ)
    (hB : ∀ z, |φ z| ≤ B) (hm : Measurable H) (hI : Integrable H) (hH₀ : ∀ x, 0 ≤ H x)
    (hH : ∀ t x y, |φ (t, (x, y))| ≤ H x) :
    MemLp (testedWholeHeatResponse β T φ) 2 volume :=
  testedWholeHeatResponse_memLp_of_integrable hβ hT hB₀ hφ hB
    (testedWholeHeatResponse_integrable_of_envelope hβ hφ hm hI hH₀ hH)

theorem testedWholeHeatResponse_memLp {β T B : ℝ} {φ : WholeKernelTest}
    {K : Set (Coordinates 4)} (hK : IsCompact K)
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (hφ : Measurable φ)
    (hB : ∀ z, |φ z| ≤ B) (hφK : ∀ t x y, x ∉ K → φ (t, (x, y)) = 0) :
    MemLp (testedWholeHeatResponse β T φ) 2 volume :=
  testedWholeHeatResponse_memLp_of_integrable hβ hT hB₀ hφ hB
    (testedWholeHeatResponse_integrable hK hβ hB₀ hφ hB hφK)

/-- The tested deterministic response is a real test for Euclidean white noise. -/
def testedWholeHeatLp {β T B : ℝ} {φ : WholeKernelTest}
    {K : Set (Coordinates 4)} (hK : IsCompact K)
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (hφ : Measurable φ)
    (hB : ∀ z, |φ z| ≤ B) (hφK : ∀ t x y, x ∉ K → φ (t, (x, y)) = 0) :
    Lp ℝ 2 (volume : Measure (Coordinates 4)) :=
  (testedWholeHeatResponse_memLp hK hβ hT hB₀ hφ hB hφK).toLp _

theorem testedWholeHeatLp_coeFn {β T B : ℝ} {φ : WholeKernelTest}
    {K : Set (Coordinates 4)} (hK : IsCompact K)
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (hφ : Measurable φ)
    (hB : ∀ z, |φ z| ≤ B) (hφK : ∀ t x y, x ∉ K → φ (t, (x, y)) = 0) :
    (⇑(testedWholeHeatLp hK hβ hT hB₀ hφ hB hφK)) =ᵐ[volume] testedWholeHeatResponse β T φ :=
  MemLp.coeFn_toLp _

/-- The whole-space limit in the manuscript, tested against a bounded test
with a compactly supported output endpoint. -/
def testedWholeGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {β T B : ℝ} {φ : WholeKernelTest} {K : Set (Coordinates 4)} (hK : IsCompact K)
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (hφ : Measurable φ)
    (hB : ∀ z, |φ z| ≤ B) (hφK : ∀ t x y, x ∉ K → φ (t, (x, y)) = 0) :
    Ω → ℝ :=
  W.evaluate (testedWholeHeatLp hK hβ hT hB₀ hφ hB hφK)

theorem testedWholeGaussian_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {β T B : ℝ} {φ : WholeKernelTest} {K : Set (Coordinates 4)} (hK : IsCompact K)
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (hφ : Measurable φ)
    (hB : ∀ z, |φ z| ≤ B) (hφK : ∀ t x y, x ∉ K → φ (t, (x, y)) = 0) :
    Measurable (testedWholeGaussian W hK hβ hT hB₀ hφ hB hφK) :=
  W.measurable_evaluate _

/-- The tested whole-space covariance is the Lebesgue integral of the two
actual deterministic heat responses. -/
theorem testedWholeGaussian_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {β T U B D : ℝ} {φ ψ : WholeKernelTest} {K K' : Set (Coordinates 4)}
    (hK : IsCompact K) (hK' : IsCompact K')
    (hβ : 0 < β) (hT : 0 ≤ T) (hU : 0 ≤ U) (hB₀ : 0 ≤ B) (hD₀ : 0 ≤ D)
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hB : ∀ z, |φ z| ≤ B) (hD : ∀ z, |ψ z| ≤ D)
    (hφK : ∀ t x y, x ∉ K → φ (t, (x, y)) = 0)
    (hψK : ∀ t x y, x ∉ K' → ψ (t, (x, y)) = 0) :
    (∫ ω, testedWholeGaussian W hK hβ hT hB₀ hφ hB hφK ω *
        testedWholeGaussian W hK' hβ hU hD₀ hψ hD hψK ω ∂P) =
      ∫ a, testedWholeHeatResponse β T φ a * testedWholeHeatResponse β U ψ a := by
  unfold testedWholeGaussian
  rw [W.integral_noise_product, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testedWholeHeatLp_coeFn hK hβ hT hB₀ hφ hB hφK,
    testedWholeHeatLp_coeFn hK' hβ hU hD₀ hψ hD hψK] with a h₁ h₂
  simp [h₁, h₂, real_inner_comm, mul_comm]

/-- A finite family of whole-space heat tests has the centered Gaussian
law with Gram matrix given by the response integrals. -/
theorem testedWholeGaussian_finiteLaw {Ω : Type*} {J : Type} [MeasurableSpace Ω] [Fintype J]
    {P : Measure Ω} (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (B : J → ℝ) (φ : J → WholeKernelTest)
    (K : J → Set (Coordinates 4)) (hK : ∀ j, IsCompact (K j))
    (hB₀ : ∀ j, 0 ≤ B j) (hφ : ∀ j, Measurable (φ j))
    (hB : ∀ j z, |φ j z| ≤ B j)
    (hφK : ∀ j t x y, x ∉ K j → φ j (t, (x, y)) = 0) :
    ∃ (d : ℕ) (A : J → Fin d → ℝ),
      P.map (fun ω j ↦ testedWholeGaussian W (hK j) hβ hT (hB₀ j) (hφ j) (hB j) (hφK j) ω) =
        (uvGaussianArray (ι := Fin d)).map (fun x j ↦ ∑ k : Fin d, A j k * x k) ∧
      ∀ i j, (∑ k : Fin d, A i k * A j k) =
        ∫ a, testedWholeHeatResponse β T (φ i) a * testedWholeHeatResponse β T (φ j) a := by
  obtain ⟨d, A, hLaw, hCov⟩ := W.finiteLaw (I := J)
    (fun j ↦ testedWholeHeatLp (hK j) hβ hT (hB₀ j) (hφ j) (hB j) (hφK j))
  refine ⟨d, A, hLaw, ?_⟩
  intro i j
  rw [hCov, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testedWholeHeatLp_coeFn (hK i) hβ hT (hB₀ i) (hφ i) (hB i) (hφK i),
    testedWholeHeatLp_coeFn (hK j) hβ hT (hB₀ j) (hφ j) (hB j) (hφK j)] with a h₁ h₂
  simp [h₁, h₂, real_inner_comm, mul_comm]

/-- The spatial weight in the whole-space theorem, with
`⟨x⟩ = √(1 + ∑ᵢ xᵢ²)`. -/
def wholeGaussianWeight (a p : ℝ) (x : Coordinates 4) : ℝ :=
  Real.exp (-a * Real.sqrt (1 + squareSum x) ^ p)

theorem wholeGaussianWeight_measurable (a : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Measurable (wholeGaussianWeight a p) := by
  have hr : Measurable (fun x : Coordinates 4 ↦ Real.sqrt (1 + squareSum x)) := by
    unfold squareSum
    fun_prop
  exact ((Real.continuous_rpow_const hp).measurable.comp hr |>.const_mul (-a)).exp

theorem wholeGaussianWeight_nonneg (a p : ℝ) (x : Coordinates 4) :
    0 ≤ wholeGaussianWeight a p x :=
  (Real.exp_pos _).le

theorem wholeGaussianWeight_le_one {a : ℝ} (ha : 0 ≤ a) (p : ℝ) (x : Coordinates 4) :
    wholeGaussianWeight a p x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

private theorem integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ Real.exp (-b * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * x)) (Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0)
        (by norm_num) le_rfl hb)
  have hright : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * |x|)) (Ioi 0) :=
    hpos.congr_fun (fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hright⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Iio, neg_zero] using hright

theorem wholeGaussianWeight_integrable {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) :
    Integrable (wholeGaussianWeight a p) := by
  have hprod := Integrable.fintype_prod (ι := Fin 4)
    (f := fun (_ : Fin 4) (x : ℝ) ↦ Real.exp (-(a / 4) * |x|))
    (fun _ ↦ integrable_exp_neg_mul_abs (by positivity : 0 < a / 4))
  refine hprod.mono' (wholeGaussianWeight_measurable a (zero_le_one.trans hp)).aestronglyMeasurable ?_
  filter_upwards with x
  let r := Real.sqrt (1 + squareSum x)
  have hS : 0 ≤ squareSum x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith)
  have hpow : r ≤ r ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr hp
  have hterm (i : Fin 4) : |x i| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    have hle : (x i) ^ 2 ≤ squareSum x :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    exact Real.sqrt_le_sqrt (hle.trans (by linarith))
  have hsum : ∑ i : Fin 4, |x i| ≤ 4 * r := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hterm i)
  rw [Real.norm_of_nonneg (wholeGaussianWeight_nonneg _ _ _), wholeGaussianWeight, ← Real.exp_sum,
    ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  change -a * r ^ p ≤ -(a / 4) * ∑ i : Fin 4, |x i|
  have hsum' := mul_le_mul_of_nonneg_left hsum (show 0 ≤ a / 4 by positivity)
  have hpow' := mul_le_mul_of_nonneg_left hpow ha.le
  linarith

/-- In the weighted whole-space theorem, multiplying any bounded measurable
test by the two spatial weights produces a valid real L² response. -/
theorem testedWholeHeatResponse_weighted_memLp {β T B a p : ℝ} {φ : WholeKernelTest}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (ha : 0 < a) (hp : 1 ≤ p)
    (hφ : Measurable φ) (hB : ∀ z, |φ z| ≤ B) :
    MemLp (testedWholeHeatResponse β T (fun z ↦
      wholeGaussianWeight a p z.2.1 * wholeGaussianWeight a p z.2.2 * φ z)) 2 volume := by
  let w := wholeGaussianWeight a p
  have hm : Measurable w := wholeGaussianWeight_measurable a (zero_le_one.trans hp)
  have h₀ : ∀ x, 0 ≤ w x := wholeGaussianWeight_nonneg a p
  have h₁ : ∀ x, w x ≤ 1 := wholeGaussianWeight_le_one ha.le p
  have hW (t : ℝ) (x y : Coordinates 4) : |w x * w y * φ (t, (x, y))| ≤ B * w x := by
    rw [abs_mul, abs_mul, abs_of_nonneg (h₀ x), abs_of_nonneg (h₀ y), mul_assoc, mul_comm B]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hB (t, (x, y))) (h₀ y)).trans ?_)
      (h₀ x)
    exact mul_le_of_le_one_left hB₀ (h₁ y)
  refine testedWholeHeatResponse_memLp_of_envelope hβ hT hB₀
    (((hm.comp (measurable_fst.comp measurable_snd)).mul
      (hm.comp (measurable_snd.comp measurable_snd))).mul hφ) ?_
    (hm.const_mul B) ((wholeGaussianWeight_integrable ha hp).const_mul B)
    (fun x ↦ mul_nonneg hB₀ (h₀ x)) hW
  rintro ⟨t, x, y⟩
  exact (hW t x y).trans (mul_le_of_le_one_right hB₀ (h₁ x))

/-- Testing the Euclidean heat limit at the weighted test used in §1.3. -/
def testedWholeGaussian_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {β T B a p : ℝ} {φ : WholeKernelTest}
    (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (ha : 0 < a) (hp : 1 ≤ p)
    (hφ : Measurable φ) (hB : ∀ z, |φ z| ≤ B) : Ω → ℝ :=
  W.evaluate ((testedWholeHeatResponse_weighted_memLp hβ hT hB₀ ha hp hφ hB).toLp _)

/-- The tested law is centered Gaussian for any finite family of actual
square-integrable Euclidean responses, including mixed spatial weights. -/
theorem testedWholeHeatResponse_finiteLaw {Ω : Type*} {J : Type} [MeasurableSpace Ω] [Fintype J]
    {P : Measure Ω} (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    (β : ℝ) (T : J → ℝ) (φ : J → WholeKernelTest)
    (h : ∀ j, MemLp (testedWholeHeatResponse β (T j) (φ j)) 2 volume) :
    ∃ (d : ℕ) (A : J → Fin d → ℝ),
      P.map (fun ω j ↦ W.evaluate ((h j).toLp _) ω) =
        (uvGaussianArray (ι := Fin d)).map (fun x j ↦ ∑ k : Fin d, A j k * x k) ∧
      ∀ i j, (∑ k : Fin d, A i k * A j k) =
        ∫ a, testedWholeHeatResponse β (T i) (φ i) a * testedWholeHeatResponse β (T j) (φ j) a := by
  obtain ⟨d, A, hLaw, hCov⟩ := W.finiteLaw (I := J) (fun j ↦ (h j).toLp _)
  refine ⟨d, A, hLaw, ?_⟩
  intro i j
  rw [hCov, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (h i), MemLp.coeFn_toLp (h j)] with a h₁ h₂
  simp [h₁, h₂, real_inner_comm, mul_comm]

/-- Restriction of the noise integration to a measurable spatial set. -/
def testedWholeNoiseCutoffLp {β T : ℝ} {φ : WholeKernelTest}
    (h : MemLp (testedWholeHeatResponse β T φ) 2 volume)
    {K : Set (Coordinates 4)} (hK : MeasurableSet K) : Lp ℝ 2 (volume : Measure (Coordinates 4)) :=
  (h.indicator hK).toLp _

theorem testedWholeNoiseCutoff_sq_error {β T : ℝ} {φ : WholeKernelTest}
    (h : MemLp (testedWholeHeatResponse β T φ) 2 volume)
    {K : Set (Coordinates 4)} (hK : MeasurableSet K) :
    ‖testedWholeNoiseCutoffLp h hK - h.toLp _‖ ^ 2 =
      ∫ x in Kᶜ, (testedWholeHeatResponse β T φ x) ^ 2 := by
  let F := testedWholeHeatResponse β T φ
  have hm : MemLp (K.indicator F) 2 (volume : Measure (Coordinates 4)) :=
    MemLp.indicator (f := F) hK h
  have hcut : (⇑(testedWholeNoiseCutoffLp h hK)) =ᵐ[volume] K.indicator F := by
    unfold testedWholeNoiseCutoffLp
    exact MemLp.coeFn_toLp (f := K.indicator F) hm
  have hfull : (⇑(h.toLp F)) =ᵐ[volume] F := MemLp.coeFn_toLp (f := F) h
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, ← integral_indicator hK.compl]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (testedWholeNoiseCutoffLp h hK) (h.toLp F),
    hcut, hfull] with x hsub hx hy
  change ⟪(testedWholeNoiseCutoffLp h hK - h.toLp F) x,
    (testedWholeNoiseCutoffLp h hK - h.toLp F) x⟫_ℝ = Kᶜ.indicator (fun y ↦ F y ^ 2) x
  rw [hsub, Pi.sub_apply, hx, hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  by_cases hmem : x ∈ K <;> simp [Set.indicator, hmem]

/-- Exhausting Euclidean space by closed balls recovers the deterministic
test on the noise in its actual L² norm. -/
theorem testedWholeNoiseCutoff_tendsto {β T : ℝ} {φ : WholeKernelTest}
    (h : MemLp (testedWholeHeatResponse β T φ) 2 volume) :
    Tendsto (fun n : ℕ ↦ testedWholeNoiseCutoffLp h
      (show MeasurableSet (Metric.closedBall (0 : Coordinates 4) n) from
        Metric.isClosed_closedBall.measurableSet))
      atTop (𝓝 (h.toLp _)) := by
  let K (n : ℕ) := Metric.closedBall (0 : Coordinates 4) n
  have hK (n : ℕ) : MeasurableSet (K n) := Metric.isClosed_closedBall.measurableSet
  have hmono : Antitone (fun n ↦ (K n)ᶜ) := by
    intro m n hmn
    exact compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))
  have hnull : (⋂ n, (K n)ᶜ) = ∅ := by
    simp only [← compl_iUnion, K, Metric.iUnion_closedBall_nat, compl_univ]
  have hI : Integrable (fun x ↦ (testedWholeHeatResponse β T φ x) ^ 2) :=
    (memLp_two_iff_integrable_sq h.1).mp h
  have hlim := hmono.tendsto_setIntegral (fun n ↦ (hK n).compl) hI.integrableOn
  rw [hnull, setIntegral_empty] at hlim
  have hsq :
      Tendsto (fun n : ℕ ↦ ‖testedWholeNoiseCutoffLp h (hK n) - h.toLp _‖ ^ 2) atTop (𝓝 0) := by
    simpa only [testedWholeNoiseCutoff_sq_error] using hlim
  have hnorm := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hnorm
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), dist_eq_norm] using hnorm

/-- The corresponding spatial Gaussian cutoffs converge in quadratic mean
on the probability space carrying the same white noise. -/
theorem testedWholeGaussian_noiseCutoff_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {β T : ℝ} {φ : WholeKernelTest} (h : MemLp (testedWholeHeatResponse β T φ) 2 volume) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
      (W.evaluate (testedWholeNoiseCutoffLp h
        (show MeasurableSet (Metric.closedBall (0 : Coordinates 4) n) from
          Metric.isClosed_closedBall.measurableSet)) ω -
          W.evaluate (h.toLp _) ω) ^ 2 ∂P) atTop (𝓝 0) := by
  exact W.tendsto_square_increment
    (g := fun n : ℕ ↦ testedWholeNoiseCutoffLp h
      (show MeasurableSet (Metric.closedBall (0 : Coordinates 4) n) from
        Metric.isClosed_closedBall.measurableSet)) (h := h.toLp _) (testedWholeNoiseCutoff_tendsto h)

end PAM4D
