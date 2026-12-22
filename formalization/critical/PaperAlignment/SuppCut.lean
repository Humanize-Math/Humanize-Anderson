import Critical.AnnulusEvenCore

/-! A bounded local majorant with a quantitative clipping loss. -/
noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory Filter Set
open scoped ENNReal
variable {α : Type} [m₀ : MeasurableSpace α] {μ : Measure α} {S : Set α} {p : ℕ}
    {X Y : α → ℂ} {B M ε D : ℝ}

theorem Bound.square_loss (h : Bound μ (2*p) X B) (hp : p ≠ 0) :
    Bound μ p (fun z => ‖X z‖^2) (B^2) := by
  have hn : 2*p ≠ 0 := by omega
  have he : (fun z => ‖‖X z‖^2‖^p) = fun z => ‖X z‖^(2*p) := by
    funext z
    rw [Real.norm_of_nonneg (sq_nonneg _),pow_mul]
  refine Bound.of_moment hp (sq_nonneg _) (h.measured.norm.pow 2) ?_ ?_
  · rw [he]
    exact h.mem.integrable_norm_pow hn
  rw [he,←pow_mul]
  exact h.moment hn

theorem clip_difference (hM : 0 < M) (x y : ℂ) :
    ‖‖x‖ - min ‖y‖ M‖ ≤ ‖x-y‖ + M⁻¹*‖x‖^2 := by
  have h := abs_le.mp (abs_norm_sub_norm_le x y)
  rw [Real.norm_eq_abs]
  by_cases hy : ‖y‖ ≤ M
  · rw [min_eq_left hy]
    exact (abs_norm_sub_norm_le _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right (le_of_not_ge hy)]
  have he : 0 ≤ M⁻¹*‖x‖^2 := by positivity
  refine abs_le.mpr ⟨by linarith only [h.1,hy,he],?_⟩
  by_cases hx : ‖x‖ ≤ M
  · linarith only [hx,norm_nonneg (x-y),he]
  have hu : ‖x‖ ≤ M⁻¹*‖x‖^2 := by
    rw [le_inv_mul_iff₀ hM,sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hx) (norm_nonneg _)
  linarith only [hu,hM,norm_nonneg (x-y)]

theorem clip_loss (hM : 0 < M) (hp : p ≠ 0) (hy : Measurable Y)
    (hx : Bound μ (2*p) X B) (he : Bound μ p (fun z => X z - Y z) ε) :
    Bound μ p (fun z => ‖X z‖ - min ‖Y z‖ M) (ε+M⁻¹*B^2) := by
  have ha := (hx.square_loss hp).scale M⁻¹
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ M⁻¹)] at ha
  have hm : AEStronglyMeasurable (fun z => ‖X z‖ - min ‖Y z‖ M) μ :=
    hx.measured.norm.sub (hy.norm.min measurable_const).aestronglyMeasurable
  refine (he.norm.add ha hp).major hm (.of_forall fun z => ?_)
  exact (clip_difference hM (X z) (Y z)).trans (le_abs_self _)

theorem constant_event [IsProbabilityMeasure μ] (hs : MeasurableSet S) (hp : p ≠ 0)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (h : μ.real S ≤ D^p) :
    Bound μ p (S.indicator (fun _ => M)) (D*M) := by
  have hm := (memLp_const (μ:=μ) (p:=(p:ℝ≥0∞)) M).indicator hs
  refine Bound.of_moment hp (mul_nonneg hD hM) hm.aestronglyMeasurable
    (hm.integrable_norm_pow hp) ?_
  have he : (fun z => ‖S.indicator (fun _ => M) z‖^p) = S.indicator (fun _ => M^p) := by
    funext z
    by_cases hz : z ∈ S <;> simp [hz,Real.norm_of_nonneg hM,hp]
  rw [he,integral_indicator_const _ hs,smul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hM _)

end Critical.Tangent.Even
