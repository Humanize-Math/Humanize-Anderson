import Critical.AnnulusEvenCore
import Critical.AnnulusEvenCell
import Critical.AnnulusEvenExcess

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open MeasureTheory Tangent.Even
set_option maxHeartbeats 260000

private theorem truncate_inside {x a : ℝ} (y : ℝ) (hx : |x| ≤ Real.exp (10*a)) :
    |x - trim a y| ≤ |x-y| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  by_cases h : Real.exp (10*a) ≤ y
  · rw [trim,min_eq_left h,max_eq_right (by linarith),abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  rw [trim,min_eq_right (le_of_not_ge h)]
  by_cases h' : y ≤ -Real.exp (10*a)
  · rw [max_eq_left h',abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    linarith
  rw [max_eq_right (le_of_not_ge h')]

private theorem weighted_inside {x a c : ℝ} (y : ℝ) (hc : 0 < c)
    (hx : |x| ≤ Real.exp (10*a)*c) : |x-c*trim a (y/c)| ≤ |x-y| := by
  have hh : |x/c| ≤ Real.exp (10*a) := by
    rw [abs_div,abs_of_pos hc]
    exact (div_le_iff₀ hc).mpr hx
  have he := mul_le_mul_of_nonneg_left (truncate_inside (y/c) hh) (abs_nonneg c)
  rwa [← abs_mul,← abs_mul,mul_sub,mul_sub,mul_div_cancel₀ _ hc.ne',
    mul_div_cancel₀ _ hc.ne'] at he

theorem clipped_readout {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X Y G : α → ℝ} {a c b e : ℝ} {p : ℕ} (hp : p ≠ 0) (hc : 0 < c)
    {U S : Set α} (hu : MeasurableSet U) (hs : MeasurableSet S)
    (hX : AEStronglyMeasurable X μ) (hG : Measurable G)
    (hg : G =ᵐ[μ] U.indicator (fun z => trim a (Y z/c)))
    (hm : ∀ᵐ z ∂μ, z ∉ S → z ∈ U ∧ |X z| ≤ Real.exp (10*a)*c)
    (hb : Bound (μ.restrict S) p X b)
    (he : Bound (μ.restrict U) p (fun z => X z-Y z) e) :
    Bound μ p (fun z => X z-c*G z) (e+(b+b)) := by
  have hh := hb.indicator hs
  refine ((he.indicator hu).norm.add (hh.norm.add hh.norm hp) hp).major
    (hX.sub (measurable_const.mul hG).aestronglyMeasurable) ?_
  filter_upwards [hg,hm] with z hz hz'
  rw [hz]
  conv_rhs => rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
  by_cases hs' : z ∈ S
  · rw [Set.indicator_of_mem hs']
    by_cases hu' : z ∈ U
    · simp only [Set.indicator_of_mem hu',Real.norm_eq_abs]
      have h := mul_le_mul_of_nonneg_left (trim_self a (Y z/c)) hc.le
      rw [abs_div,abs_of_pos hc,mul_div_cancel₀ _ hc.ne'] at h
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_pos hc]
      linarith only [h,abs_sub_abs_le_abs_sub (Y z) (X z),abs_sub_comm (Y z) (X z)]
    simp only [Set.indicator_of_not_mem hu',mul_zero,sub_zero,norm_zero,zero_add]
    exact le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨hu',hx⟩ := hz' hs'
  simp only [Set.indicator_of_mem hu',Set.indicator_of_not_mem hs',norm_zero,add_zero,Real.norm_eq_abs]
  exact weighted_inside _ hc hx

end Critical.Shield.Method.Vary.Gauge.Shot
