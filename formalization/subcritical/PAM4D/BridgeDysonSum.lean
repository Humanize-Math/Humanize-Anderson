import PAM4D.BridgeDuhamel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The sum of the bounded-potential Dyson series and its Duhamel equation. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def bridgeDysonKernel {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (T : ℝ) (x y : X) : ℂ :=
  ∑' n, bridgeDysonTerm μ p U n T x y

private theorem summable_bridgeDyson_norm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (M T : ℝ) (x y : X)
    (hBound : ∀ n, ‖bridgeDysonTerm μ p U n T x y‖ ≤ (p T x y).toReal *
      ((M * T) ^ n / (n.factorial : ℝ))) :
    Summable (fun n => ‖bridgeDysonTerm μ p U n T x y‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound
    ((Real.summable_pow_div_factorial (M * T)).mul_left (p T x y).toReal)

theorem bridgeDysonKernel_absolute_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (M T : ℝ) (x y : X)
    (hBound : ∀ n, ‖bridgeDysonTerm μ p U n T x y‖ ≤ (p T x y).toReal *
      ((M * T) ^ n / (n.factorial : ℝ))) :
    (∑' n, ‖bridgeDysonTerm μ p U n T x y‖) ≤ (p T x y).toReal * Real.exp (M * T) := by
  have hExp := Real.summable_pow_div_factorial (M * T)
  calc
    _ ≤ ∑' n : ℕ, (p T x y).toReal * ((M * T) ^ n / (n.factorial : ℝ)) :=
      (summable_bridgeDyson_norm μ p U M T x y hBound).tsum_le_tsum hBound (hExp.mul_left _)
    _ = _ := by rw [hExp.tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem bridgeDysonKernel_norm_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (M T : ℝ) (x y : X)
    (hBound : ∀ n, ‖bridgeDysonTerm μ p U n T x y‖ ≤ (p T x y).toReal *
      ((M * T) ^ n / (n.factorial : ℝ))) :
    ‖bridgeDysonKernel μ p U T x y‖ ≤ (p T x y).toReal * Real.exp (M * T) :=
  (norm_tsum_le_tsum_norm (summable_bridgeDyson_norm μ p U M T x y hBound)).trans
    (bridgeDysonKernel_absolute_bound μ p U M T x y hBound)

/-- Joint measurability on positive times, using the zero extension elsewhere. -/
private theorem bridgeDysonTerm_positive_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y,
      (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (U : X → ℂ) (hMeas : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M)
    (n : ℕ) : Measurable ({z : ℝ × X × X | 0 < z.1}.indicator
      (fun z => bridgeDysonTerm μ p U n z.1 z.2.1 z.2.2)) := by
  let A := ℝ × X × X
  let pos : Set A := {z | 0 < z.1}
  have hPosSet : MeasurableSet pos := measurableSet_lt measurable_const measurable_fst
  have hEndpoint {t : ℝ} (ht : 0 < t) (x y : X) : (p t x y).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hPos ht x y).ne' (hFin ht x y).ne).ne'
  induction n with
  | zero =>
    have hEq : pos.indicator (fun z => bridgeDysonTerm μ p U 0 z.1 z.2.1 z.2.2) =
        pos.indicator (fun z => (p z.1 z.2.1 z.2.2).toReal • (1 : ℂ)) := by
      funext z
      by_cases hz : z ∈ pos
      · simp only [indicator_of_mem hz]
        exact bridgeDysonTerm_zero μ p U z.1 z.2.1 z.2.2 (hEndpoint hz z.2.1 z.2.2)
      · simp [indicator_of_not_mem hz]
    rw [hEq]
    exact (hp.ennreal_toReal.smul measurable_const).indicator hPosSet
  | succ n ih =>
    let D : A → ℂ := pos.indicator (fun z => bridgeDysonTerm μ p U n z.1 z.2.1 z.2.2)
    let B := A × ℝ
    let F : B × X → ℂ := fun z =>
      (p (z.1.1.1 - z.1.2) z.1.1.2.1 z.2).toReal • (U z.2 * D (z.1.2, z.2, z.1.1.2.2))
    have ht : Measurable (fun z : B × X => z.1.2) := measurable_snd.comp measurable_fst
    have hT : Measurable (fun z : B × X => z.1.1.1) := measurable_fst.comp (measurable_fst.comp measurable_fst)
    have hx : Measurable (fun z : B × X => z.1.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
    have hy : Measurable (fun z : B × X => z.1.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
    have hF : Measurable F := (hp.comp ((hT.sub ht).prodMk (hx.prodMk measurable_snd))).ennreal_toReal.smul
      ((hMeas.comp measurable_snd).mul (ih.comp (ht.prodMk (measurable_snd.prodMk hy))))
    let time : Set B := {z | z.2 ∈ Ioo (0 : ℝ) z.1.1}
    have hTime : MeasurableSet time := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
    let J : B → ℂ := time.indicator (fun z => ∫ w, F (z, w) ∂μ)
    have hJ : Measurable J := hF.stronglyMeasurable.integral_prod_right'.measurable.indicator hTime
    have hEq : pos.indicator (fun z => bridgeDysonTerm μ p U (n + 1) z.1 z.2.1 z.2.2) =
        pos.indicator (fun z => ∫ s, J (z, s)) := by
      funext z
      by_cases hz : z ∈ pos
      · rw [indicator_of_mem hz, indicator_of_mem hz,
          bridgeDysonTerm_duhamel μ p hp hFin hPos hSem U hMeas hM hU n hz]
        have hSection : (fun s => J (z, s)) = (Ioo (0 : ℝ) z.1).indicator
            (fun s => ∫ w, F ((z, s), w) ∂μ) := rfl
        rw [hSection, integral_indicator measurableSet_Ioo]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        apply integral_congr_ae
        filter_upwards with w
        have hmem : (s, w, z.2.2) ∈ pos := hs.1
        dsimp only [F, D]
        rw [indicator_of_mem hmem]
      · simp [indicator_of_not_mem hz]
    rw [hEq]
    exact hJ.stronglyMeasurable.integral_prod_right'.measurable.indicator hPosSet

theorem bridgeDysonKernel_duhamel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y,
      (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (U : X → ℂ) (hMeas : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M)
    (hBound : ∀ n {t : ℝ}, 0 < t → ∀ x y,
      ‖bridgeDysonTerm μ p U n t x y‖ ≤ (p t x y).toReal * ((M * t) ^ n / (n.factorial : ℝ)))
    {T : ℝ} (hT : 0 < T) (x y : X) :
    bridgeDysonKernel μ p U T x y = (p T x y).toReal • (1 : ℂ) + ∫ t in Ioo (0 : ℝ) T,
      ∫ z, (p (T - t) x z).toReal • (U z * bridgeDysonKernel μ p U t z y) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  let ρ := ν.prod μ
  let W : ℝ × X → ℝ≥0∞ := fun a => p (T - a.1) x a.2 * p a.1 a.2 y
  have hL : Measurable (fun a : ℝ × X => p (T - a.1) x a.2) :=
    hp.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hR : Measurable (fun a : ℝ × X => p a.1 a.2 y) :=
    hp.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hW : Measurable W := hL.mul hR
  have hTime : ∀ᵐ t ∂ν, t ∈ Ioo (0 : ℝ) T := ae_restrict_mem measurableSet_Ioo
  have hTimeProd : ∀ᵐ a : ℝ × X ∂ρ, a.1 ∈ Ioo (0 : ℝ) T :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) T)))).mpr
      (hTime.mono fun _ ht => Eventually.of_forall fun _ => ht)
  have hMass : (∫⁻ a, W a ∂ρ) = ν univ * p T x y := by
    rw [lintegral_prod _ hW.aemeasurable]
    calc
      _ = ∫⁻ _ : ℝ, p T x y ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hTime] with t ht
        simpa only [W, sub_add_cancel] using hSem (sub_pos.mpr ht.2) ht.1 x y
      _ = _ := by rw [lintegral_const, mul_comm]
  have hν : ν univ ≠ ∞ := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hWint : Integrable (fun a => (W a).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top hW.aemeasurable
      (hMass.trans_ne (ENNReal.mul_ne_top hν (hFin hT x y).ne))
  let timePos : Set (ℝ × X × X) := {a | 0 < a.1}
  let F (n : ℕ) (a : ℝ × X) : ℂ := (p (T - a.1) x a.2).toReal •
    (U a.2 * timePos.indicator (fun b => bridgeDysonTerm μ p U n b.1 b.2.1 b.2.2) (a.1, a.2, y))
  let K (a : ℝ × X) : ℂ := (p (T - a.1) x a.2).toReal •
    (U a.2 * bridgeDysonKernel μ p U a.1 a.2 y)
  let c (n : ℕ) : ℝ := (M * T) ^ n / (n.factorial : ℝ)
  let B (n : ℕ) (a : ℝ × X) : ℝ := (W a).toReal * M * c n
  have hc : Summable c := Real.summable_pow_div_factorial (M * T)
  have hF (n : ℕ) : Measurable (F n) := hL.ennreal_toReal.smul ((hMeas.comp measurable_snd).mul
    ((bridgeDysonTerm_positive_measurable μ p hp hFin hPos hSem U hMeas hM hU n).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))
  have hFeq (n : ℕ) (t : ℝ) (z : X) (ht : 0 < t) :
      F n (t, z) = (p (T - t) x z).toReal • (U z * bridgeDysonTerm μ p U n t z y) := by
    have ht' : (t, z, y) ∈ timePos := ht
    simp only [F, indicator_of_mem ht']
  have hFB (n : ℕ) : ∀ᵐ a ∂ρ, ‖F n a‖ ≤ B n a := by
    filter_upwards [hTimeProd] with a ha
    rcases a with ⟨t, z⟩
    have hpow : (M * t) ^ n / (n.factorial : ℝ) ≤ c n :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hM ha.1.le)
        (mul_le_mul_of_nonneg_left ha.2.le hM) n) (Nat.cast_nonneg _)
    rw [hFeq n t z ha.1, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_mul]
    calc
      _ ≤ (p (T - t) x z).toReal * (M * ((p t z y).toReal * c n)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hU z) ?_ (norm_nonneg _) hM) ENNReal.toReal_nonneg
        exact (hBound n ha.1 z y).trans (mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg)
      _ = B n (t, z) := by simp only [B, W, ENNReal.toReal_mul]; ring
  have hBs (a : ℝ × X) : Summable (fun n => B n a) := hc.mul_left _
  have hBInt : Integrable (fun a => ∑' n, B n a) ρ := by
    simpa only [B, hc.tsum_mul_left] using (hWint.mul_const M).mul_const (∑' n, c n)
  have hKlim : ∀ᵐ a ∂ρ, HasSum (fun n => F n a) (K a) := by
    filter_upwards [hTimeProd] with a ha
    rcases a with ⟨t, z⟩
    have hS := (summable_bridgeDyson_norm μ p U M t z y (fun n => hBound n ha.1 z y)).of_norm
    simpa only [fun n => hFeq n t z ha.1, K, bridgeDysonKernel] using
      (hS.hasSum.mul_left (U z)).const_smul (p (T - t) x z).toReal
  have hFInt (n : ℕ) : Integrable (F n) ρ :=
    ((hWint.mul_const M).mul_const (c n)).mono' (hF n).aestronglyMeasurable (hFB n)
  have hKMeas : AEStronglyMeasurable K ρ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ =>
      (Finset.range n).aestronglyMeasurable_sum fun i _ => (hF i).aestronglyMeasurable)
      (hKlim.mono fun _ h => h.tendsto_sum_nat)
  have hKInt : Integrable K ρ := by
    apply hBInt.mono' hKMeas
    filter_upwards [hKlim, eventually_countable_forall.2 hFB] with a ha hB
    have hNormSummable : Summable (fun n => ‖F n a‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hB (hBs a)
    rw [← ha.tsum_eq]
    exact (norm_tsum_le_tsum_norm hNormSummable).trans (hNormSummable.tsum_le_tsum hB (hBs a))
  have hIntegrate := (hasSum_integral_of_dominated_convergence B (fun n => (hF n).aestronglyMeasurable)
    hFB (Eventually.of_forall hBs) hBInt hKlim).tsum_eq
  have hRec (n : ℕ) : bridgeDysonTerm μ p U (n + 1) T x y = ∫ a, F n a ∂ρ := by
    rw [bridgeDysonTerm_duhamel μ p hp hFin hPos hSem U hMeas hM hU n hT x y, integral_prod _ (hFInt n)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    apply integral_congr_ae
    exact Eventually.of_forall fun z => (hFeq n t z ht.1).symm
  have hST := (summable_bridgeDyson_norm μ p U M T x y (fun n => hBound n hT x y)).of_norm
  rw [bridgeDysonKernel, hST.tsum_eq_zero_add,
    bridgeDysonTerm_zero μ p U T x y (ENNReal.toReal_pos (hPos hT x y).ne' (hFin hT x y).ne).ne']
  simp_rw [hRec]
  rw [hIntegrate, integral_prod K hKInt]

theorem euclidean_bridgeDysonKernel_absolute_bound (U : Space4 → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    (∑' n, ‖bridgeDysonTerm volume euclideanHeatTransition U n T x y‖) ≤
      euclideanHeat4 T (x - y) * Real.exp (M * T) := by
  simpa only [euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using
    bridgeDysonKernel_absolute_bound volume euclideanHeatTransition U M T x y
      (fun n => by simpa only [euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using
        euclidean_bridgeDysonTerm_bound U hM hU n hT x y)

theorem periodic_bridgeDysonKernel_absolute_bound {L : ℝ} (hL : 0 < L) (U : Space4 → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    (∑' n, ‖bridgeDysonTerm (periodMeasure4 L) (periodicHeatTransition L) U n T x y‖) ≤
      periodHeat4Real L T (x - y) * Real.exp (M * T) :=
  bridgeDysonKernel_absolute_bound (periodMeasure4 L) (periodicHeatTransition L) U M T x y
    (fun n => periodic_bridgeDysonTerm_bound hL U hM hU n hT x y)

theorem euclidean_bridgeDysonKernel_duhamel (U : Space4 → ℂ) (hMeas : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    bridgeDysonKernel volume euclideanHeatTransition U T x y =
      euclideanHeat4 T (x - y) • (1 : ℂ) + ∫ t in Ioo (0 : ℝ) T,
      ∫ z, euclideanHeat4 (T - t) (x - z) •
        (U z * bridgeDysonKernel volume euclideanHeatTransition U t z y) := by
  simpa only [euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using
    bridgeDysonKernel_duhamel volume euclideanHeatTransition euclideanHeatTransition_joint_measurable
      (fun _ => euclideanHeatTransition_lt_top _) euclideanHeatTransition_pos euclideanHeatTransition_semigroup
      U hMeas hM hU (fun n _ ht z w => by
        simpa only [euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using
          euclidean_bridgeDysonTerm_bound U hM hU n ht z w) hT x y

theorem periodic_bridgeDysonKernel_duhamel {L : ℝ} (hL : 0 < L) (U : Space4 → ℂ) (hMeas : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) U T x y =
      periodHeat4Real L T (x - y) • (1 : ℂ) + ∫ t in Ioo (0 : ℝ) T,
      ∫ z, periodHeat4Real L (T - t) (x - z) •
        (U z * bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) U t z y) ∂periodMeasure4 L := by
  letI := periodMeasure4_finite hL
  exact bridgeDysonKernel_duhamel (periodMeasure4 L) (periodicHeatTransition L)
    (periodicHeatTransition_joint_measurable L) (periodicHeatTransition_lt_top hL) periodicHeatTransition_pos
    (fun hs ht => periodHeat4_semigroup hL hs ht) U hMeas hM hU
    (fun n _ ht z w => periodic_bridgeDysonTerm_bound hL U hM hU n ht z w) hT x y

end PAM4D
