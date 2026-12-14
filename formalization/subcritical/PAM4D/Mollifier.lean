import PAM4D.Localization
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Compactly supported periodic kernels

The support bound works on a fixed stencil of integer lifts after choosing
a fundamental representative. Its cardinality is independent of the period.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def mollifierStencil (n : ℕ) (R : ℝ) : Finset (Grid n) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (-⌈R + 1⌉) ⌈R + 1⌉)

theorem mollifierStencil_card (n : ℕ) (R : ℝ) :
    (mollifierStencil n R).card = ((⌈R + 1⌉ + 1 - -⌈R + 1⌉ : ℤ).toNat) ^ n := by
  simp [mollifierStencil, Fintype.card_piFinset, Int.card_Icc]

def centerPeriod (n : ℕ) (L : ℝ) (x : Coordinates n) : Coordinates n :=
  x - gridPoint L (fun j => ⌊x j / L⌋)

theorem centerPeriod_mem_periodCell {n : ℕ} {L : ℝ} (hL : 0 < L) (x : Coordinates n) :
    centerPeriod n L x ∈ periodCell L := by
  rw [periodCell_eq_pi hL]
  apply mem_univ_pi.mpr
  intro j
  change 0 ≤ x j - L * (⌊x j / L⌋ : ℝ) ∧ x j - L * (⌊x j / L⌋ : ℝ) < L
  have hl := (le_div_iff₀ hL).mp (Int.floor_le (x j / L))
  have hu := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x j / L))
  constructor <;> nlinarith only [hl, hu]

theorem centerPeriod_measurable (n : ℕ) (L : ℝ) : Measurable (centerPeriod n L) := by
  apply measurable_pi_lambda
  intro j
  have hj : Measurable (fun x : Coordinates n => x j) := measurable_pi_apply j
  exact hj.sub ((measurable_of_countable (fun k : ℤ => L * (k : ℝ))).comp
    (Int.measurable_floor.comp (hj.div_const L)))

/-- Every translate that meets the support box lies in the same integer
stencil, for every `L ≥ 1` and every point in the fundamental cell. -/
theorem support_translate_mem_stencil {n : ℕ} {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R)
    {x : Coordinates n} (hx : x ∈ periodCell L) {k : Grid n}
    (hk : ‖x + gridPoint L k‖ ≤ R) : k ∈ mollifierStencil n R := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  rw [periodCell_eq_pi hLpos] at hx
  apply Fintype.mem_piFinset.mpr
  intro j
  have hxj := mem_univ_pi.mp hx j
  have hkj := (pi_norm_le_iff_of_nonneg hR).mp hk j
  have hkj' : |x j + L * (k j : ℝ)| ≤ R := hkj
  have hmul : |(k j : ℝ)| * L ≤ R + L := by
    have h := abs_add_le (x j + L * (k j : ℝ)) (-(x j))
    rw [show x j + L * (k j : ℝ) + -x j = L * (k j : ℝ) by ring,
      abs_neg, abs_mul, abs_of_nonneg hLpos.le, mul_comm L, abs_of_nonneg hxj.1] at h
    linarith [hxj.2]
  have hsmall : |(k j : ℝ)| ≤ R + 1 := by
    apply le_of_mul_le_mul_right _ hLpos
    exact hmul.trans (by nlinarith [mul_nonneg hR (sub_nonneg.mpr hL)])
  have hc : R + 1 ≤ (⌈R + 1⌉ : ℤ) := Int.le_ceil _
  have hI := abs_le.mp (hsmall.trans hc)
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hI.1, by exact_mod_cast hI.2⟩

def mollifierPeriodize {n : ℕ} (L : ℝ) (f : Coordinates n → ℂ) (x : Coordinates n) : ℂ :=
  ∑' k : Grid n, f (x + gridPoint L k)

theorem mollifierPeriodize_add_gridPoint {n : ℕ} (L : ℝ) (f : Coordinates n → ℂ)
    (x : Coordinates n) (i : Grid n) :
    mollifierPeriodize L f (x + gridPoint L i) = mollifierPeriodize L f x := by
  unfold mollifierPeriodize
  simp_rw [add_assoc, ← gridPoint_add]
  exact (Equiv.addLeft i).tsum_eq (fun k : Grid n => f (x + gridPoint L k))

theorem mollifierPeriodize_eq_stencil {n : ℕ} {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R)
    (f : Coordinates n → ℂ) (hSupport : ∀ x, R < ‖x‖ → f x = 0)
    {x : Coordinates n} (hx : x ∈ periodCell L) :
    mollifierPeriodize L f x = ∑ k ∈ mollifierStencil n R, f (x + gridPoint L k) := by
  unfold mollifierPeriodize
  apply tsum_eq_sum
  intro k hk
  apply hSupport
  exact lt_of_not_ge (fun h => hk (support_translate_mem_stencil hL hR hx h))

theorem mollifierPeriodize_eq_center {n : ℕ} (L : ℝ) (f : Coordinates n → ℂ) (x : Coordinates n) :
    mollifierPeriodize L f x = mollifierPeriodize L f (centerPeriod n L x) := by
  let k : Grid n := fun j => ⌊x j / L⌋
  have h : centerPeriod n L x + gridPoint L k = x := sub_add_cancel _ _
  exact (congrArg (mollifierPeriodize L f) h.symm).trans
    (mollifierPeriodize_add_gridPoint L f (centerPeriod n L x) k)

theorem mollifierPeriodize_measurable {n : ℕ} {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R)
    (f : Coordinates n → ℂ) (hf : Measurable f) (hSupport : ∀ x, R < ‖x‖ → f x = 0) :
    Measurable (mollifierPeriodize L f) := by
  have heq (x : Coordinates n) : mollifierPeriodize L f x =
      ∑ k ∈ mollifierStencil n R, f (centerPeriod n L x + gridPoint L k) :=
    (mollifierPeriodize_eq_center L f x).trans
      (mollifierPeriodize_eq_stencil hL hR f hSupport (centerPeriod_mem_periodCell (by linarith) x))
  rw [funext heq]
  exact Finset.measurable_sum _ fun k _ => hf.comp ((centerPeriod_measurable n L).add_const _)

/-- Uniform supremum bound, as in `uvl:compact-periodization`. -/
theorem mollifierPeriodize_sup {n : ℕ} {L R M : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R)
    (f : Coordinates n → ℂ) (hSupport : ∀ x, R < ‖x‖ → f x = 0)
    (hBound : ∀ x, ‖f x‖ ≤ M) (x : Coordinates n) :
    ‖mollifierPeriodize L f x‖ ≤ ((mollifierStencil n R).card : ℝ) * M := by
  rw [mollifierPeriodize_eq_center L f x,
    mollifierPeriodize_eq_stencil hL hR f hSupport (centerPeriod_mem_periodCell (by linarith) x)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ mollifierStencil n R, M := Finset.sum_le_sum fun k _ => hBound _
    _ = _ := by simp

/-- Weighted `L¹` part of `uvl:compact-periodization`. The lift weight `W`
may be the actual Euclidean weight, while `w` is minimized over all lifts. -/
theorem mollifierPeriodize_weighted_lintegral {n : ℕ} {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R)
    (f : Coordinates n → ℂ) (hf : Measurable f) (hSupport : ∀ x, R < ‖x‖ → f x = 0)
    (w W : Coordinates n → ℝ≥0∞) (hW : Measurable W)
    (hweights : ∀ x (k : Grid n), w x ≤ W (x + gridPoint L k)) :
    (∫⁻ x in periodCell L, w x * ‖mollifierPeriodize L f x‖ₑ) ≤ ∫⁻ x, W x * ‖f x‖ₑ := by
  refine le_trans ?_ (lintegral_periodize_weighted_le (by linarith) w W _ hW hf.enorm hweights)
  apply setLIntegral_mono' (periodCell_measurable (by linarith))
  intro x hx
  apply mul_le_mul_left' _ (w x)
  rw [mollifierPeriodize_eq_stencil hL hR f hSupport hx]
  calc
    _ ≤ ∑ k ∈ mollifierStencil n R, ‖f (x + gridPoint L k)‖ₑ := by
      simp_rw [← ofReal_norm_eq_enorm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ _ := ENNReal.sum_le_tsum _

private theorem integrable_bounded_product {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : X → ℂ) (hf : Measurable f) (hg : Integrable g μ) {M : ℝ}
    (hBound : ∀ x, ‖f x‖ ≤ M) : Integrable (fun x => f x * g x) μ := by
  refine (hg.norm.const_mul M).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)

private theorem gridPoint_neg' {n : ℕ} (L : ℝ) (k : Grid n) :
    gridPoint L (-k) = -(gridPoint L k) := by
  funext j
  simp [gridPoint]

/-- Compact convolution unfolds exactly on the torus. Taking `g(y)=f(-y)`
gives the mollified covariance as the periodization of the Euclidean
autocorrelation, with the original Lebesgue normalization. -/
theorem mollifierPeriodize_convolution {n : ℕ} {L Rf Rg M : ℝ} (hL : 1 ≤ L)
    (hRf : 0 ≤ Rf) (hRg : 0 ≤ Rg) (f g : Coordinates n → ℂ)
    (hf : Measurable f) (hg : Measurable g) (hgInt : Integrable g)
    (hSupportF : ∀ x, Rf < ‖x‖ → f x = 0) (hSupportG : ∀ x, Rg < ‖x‖ → g x = 0)
    (hBoundF : ∀ x, ‖f x‖ ≤ M) (x : Coordinates n) :
    (∫ y in periodCell L, mollifierPeriodize L f (x - y) * mollifierPeriodize L g y) =
      mollifierPeriodize L (fun x => ∫ y, f (x - y) * g y) x := by
  classical
  let F := mollifierPeriodize L f
  let H := fun y => F (x - y) * g y
  have hFm : Measurable (fun y => F (x - y)) :=
    (mollifierPeriodize_measurable hL hRf f hf hSupportF).comp (measurable_const.sub measurable_id)
  have hHm : Measurable H := hFm.mul hg
  have hHint : Integrable H := integrable_bounded_product (fun y => F (x - y)) g hFm hgInt
    (fun y => mollifierPeriodize_sup hL hRf f hSupportF hBoundF (x - y))
  have hperiod (y : Coordinates n) (k : Grid n) : F (x - (y + gridPoint L k)) = F (x - y) := by
    have heq : x - (y + gridPoint L k) = (x - y) + gridPoint L (-k) := by
      rw [gridPoint_neg']
      abel
    rw [heq]
    exact mollifierPeriodize_add_gridPoint L f (x - y) (-k)
  have hUnfold (y : Coordinates n) : F (x - y) * mollifierPeriodize L g y =
      mollifierPeriodize L H y := by
    unfold mollifierPeriodize H
    simp_rw [hperiod]
    exact tsum_mul_left.symm
  let R := Rf + ‖x‖ + Rg
  let S := mollifierStencil n R
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hxzero : (0 : Coordinates n) ∈ periodCell L := by
    rw [periodCell_eq_pi (zero_lt_one.trans_le hL)]
    exact mem_univ_pi.mpr fun _ => ⟨le_rfl, zero_lt_one.trans_le hL⟩
  have hZero {k : Grid n} (hk : k ∉ S) (y : Coordinates n) :
      f (x + gridPoint L k - y) * g y = 0 := by
    by_contra h
    have h₁ : ‖x + gridPoint L k - y‖ ≤ Rf := le_of_not_gt
      (fun h' => h (by rw [hSupportF _ h', zero_mul]))
    have h₂ : ‖y‖ ≤ Rg := le_of_not_gt (fun h' => h (by rw [hSupportG _ h', mul_zero]))
    have hgrid : ‖gridPoint L k‖ ≤ R := calc
      _ = ‖((x + gridPoint L k - y) - x) + y‖ := by congr 1; abel
      _ ≤ ‖x + gridPoint L k - y‖ + ‖x‖ + ‖y‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      _ ≤ _ := add_le_add (add_le_add_right h₁ _) h₂
    exact hk (support_translate_mem_stencil hL hR hxzero (by simpa only [zero_add] using hgrid))
  have hSum (y : Coordinates n) : H y = ∑ k ∈ S, f (x + gridPoint L k - y) * g y := by
    unfold H F mollifierPeriodize
    rw [← tsum_mul_right]
    simp_rw [show ∀ k : Grid n, x - y + gridPoint L k = x + gridPoint L k - y from fun _ => by abel]
    exact tsum_eq_sum (fun k hk => hZero hk y)
  have hIntTerm (k : Grid n) : Integrable (fun y => f (x + gridPoint L k - y) * g y) :=
    integrable_bounded_product (fun y => f (x + gridPoint L k - y)) g
      (hf.comp (measurable_const.sub measurable_id)) hgInt (fun _ => hBoundF _)
  calc
    _ = ∫ y in periodCell L, mollifierPeriodize L H y := integral_congr_ae (Filter.Eventually.of_forall hUnfold)
    _ = ∫ y, H y := integral_complex_periodize (by linarith) hHm hHint
    _ = ∑ k ∈ S, ∫ y, f (x + gridPoint L k - y) * g y := by
      simp_rw [hSum]
      exact integral_finset_sum _ (fun k _ => hIntTerm k)
    _ = _ := by
      symm
      unfold mollifierPeriodize
      apply tsum_eq_sum
      intro k hk
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall (hZero hk))

def periodicLiftWeight {n : ℕ} (L : ℝ) (W : Coordinates n → ℝ) (x : Coordinates n) : ℝ≥0∞ :=
  ⨅ k : Grid n, ENNReal.ofReal (W (x + gridPoint L k))

/-- Compactness supplies finite uniform constants for both periodized
bounds. The lift weight can be any nonnegative continuous Euclidean weight,
including the polynomial weight of `uvl:compact-periodization`. -/
theorem compact_mollifier_uniform {n : ℕ} (f : Coordinates n → ℂ) (hf : Continuous f)
    (hcompact : HasCompactSupport f) (W : Coordinates n → ℝ) (hW : Continuous W)
    (hWnonneg : ∀ x, 0 ≤ W x) :
    ∃ Csup : ℝ, ∃ Cweight : ℝ≥0∞, 0 ≤ Csup ∧ Cweight < ∞ ∧ ∀ {L : ℝ}, 1 ≤ L →
      (∀ x, ‖mollifierPeriodize L f x‖ ≤ Csup) ∧
      (∫⁻ x in periodCell L, periodicLiftWeight L W x * ‖mollifierPeriodize L f x‖ₑ) ≤ Cweight := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Coordinates n)).mp hcompact.isBounded
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp (hcompact.image hf).isBounded
  let R := max R₀ 0
  let M := max M₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  have hSupport (x : Coordinates n) (hx : R < ‖x‖) : f x = 0 := by
    by_contra hn
    have hmem : x ∈ tsupport f := subset_closure hn
    have hb := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    exact (not_le_of_gt hx) (hb.trans (le_max_left _ _))
  have hBound (x : Coordinates n) : ‖f x‖ ≤ M := by
    by_cases h : f x = 0
    · simpa only [h, norm_zero] using hM
    have hb := hM₀ ⟨x, subset_closure h, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    exact hb.trans (le_max_left _ _)
  let C := ∫⁻ x, ENNReal.ofReal (W x) * ‖f x‖ₑ
  have hInt : Integrable (fun x => (W x : ℂ) * f x) :=
    ((Complex.continuous_ofReal.comp hW).mul hf).integrable_of_hasCompactSupport hcompact.mul_left
  have hFin := hasFiniteIntegral_iff_enorm.mp hInt.hasFiniteIntegral
  have hC : C < ∞ := by
    convert hFin using 1
    apply lintegral_congr
    intro x
    rw [enorm_mul, ← ofReal_norm_eq_enorm (W x : ℂ), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hWnonneg x)]
  refine ⟨(mollifierStencil n R).card * M, C, by positivity, hC, ?_⟩
  intro L hL
  exact ⟨mollifierPeriodize_sup hL hR f hSupport hBound,
    mollifierPeriodize_weighted_lintegral hL hR f hf.measurable hSupport _ _
      hW.measurable.ennreal_ofReal (fun x k => iInf_le _ k)⟩

/-- Every fixed finite family of compact smooth profiles has one pair of
period-uniform constants. -/
theorem compact_mollifier_uniform_family {n : ℕ} {I : Type*} [Fintype I]
    (f : I → Coordinates n → ℂ) (hf : ∀ i, Continuous (f i))
    (hcompact : ∀ i, HasCompactSupport (f i))
    (W : Coordinates n → ℝ) (hW : Continuous W) (hWnonneg : ∀ x, 0 ≤ W x) :
    ∃ Csup : ℝ, ∃ Cweight : ℝ≥0∞, 0 ≤ Csup ∧ Cweight < ∞ ∧ ∀ i, ∀ {L : ℝ}, 1 ≤ L →
      (∀ x, ‖mollifierPeriodize L (f i) x‖ ≤ Csup) ∧
      (∫⁻ x in periodCell L, periodicLiftWeight L W x * ‖mollifierPeriodize L (f i) x‖ₑ) ≤ Cweight := by
  classical
  choose A B h using fun i => compact_mollifier_uniform (f i) (hf i) (hcompact i) W hW hWnonneg
  refine ⟨∑ i, A i, ∑ i, B i, Finset.sum_nonneg (fun i _ => (h i).1), ?_, ?_⟩
  · exact ENNReal.sum_lt_top.mpr fun i _ => (h i).2.1
  · intro i L hL
    obtain ⟨hiA, hiB⟩ := (h i).2.2 hL
    exact ⟨fun x => (hiA x).trans (Finset.single_le_sum (fun j _ => (h j).1) (Finset.mem_univ i)),
      hiB.trans (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i))⟩

def coordinateDirection {n : ℕ} (j : Fin n) : Coordinates n := fun i => if i = j then 1 else 0

def mollifierCoordinateDerivative {n k : ℕ} (f : Coordinates n → ℂ) (dirs : Fin k → Fin n)
    (x : Coordinates n) : ℂ := iteratedFDeriv ℝ k f x (fun j => coordinateDirection (dirs j))

/-- The compact periodization bound holds simultaneously for all coordinate
derivatives through order `B`. Evaluation of the full Fréchet derivative
at coordinate vectors preserves compact support. -/
theorem compact_mollifier_coordinate_derivatives {n : ℕ} (B : ℕ) (f : Coordinates n → ℂ)
    (hf : ContDiff ℝ (↑(⊤ : ENat)) f) (hcompact : HasCompactSupport f)
    (W : Coordinates n → ℝ) (hW : Continuous W) (hWnonneg : ∀ x, 0 ≤ W x) :
    ∃ Csup : ℝ, ∃ Cweight : ℝ≥0∞, 0 ≤ Csup ∧ Cweight < ∞ ∧
      ∀ k : Fin (B + 1), ∀ dirs : Fin k.val → Fin n, ∀ {L : ℝ}, 1 ≤ L →
        (∀ x, ‖mollifierPeriodize L (mollifierCoordinateDerivative f dirs) x‖ ≤ Csup) ∧
        (∫⁻ x in periodCell L, periodicLiftWeight L W x *
          ‖mollifierPeriodize L (mollifierCoordinateDerivative f dirs) x‖ₑ) ≤ Cweight := by
  let I := Σ k : Fin (B + 1), Fin k.val → Fin n
  let prof : I → Coordinates n → ℂ := fun i => mollifierCoordinateDerivative f i.2
  have hCont (i : I) : Continuous (prof i) :=
    (ContinuousMultilinearMap.apply ℝ _ ℂ (fun j => coordinateDirection (i.2 j))).continuous.comp
      ((contDiff_infty.mp hf i.1.val).continuous_iteratedFDeriv le_rfl)
  have hSupport (i : I) : HasCompactSupport (prof i) := by
    refine (hcompact.iteratedFDeriv (𝕜 := ℝ) i.1.val).of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx
    change prof i x ≠ 0 at hx
    change iteratedFDeriv ℝ i.1.val f x ≠ 0
    intro hzero
    exact hx (by simp [prof, mollifierCoordinateDerivative, hzero])
  obtain ⟨Csup, Cweight, hSup, hWeight, h⟩ :=
    compact_mollifier_uniform_family prof hCont hSupport W hW hWnonneg
  exact ⟨Csup, Cweight, hSup, hWeight, fun k dirs _ hL => h ⟨k, dirs⟩ hL⟩

end PAM4D
