import Critical.AnnulusEvenCore
import Critical.AnnulusEvenCell
import Critical.AnnulusEvenExcess

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open MeasureTheory Tangent.Even
set_option maxHeartbeats 260000

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X G : α → ℝ} {a c r D T : ℝ} {S : Set α}

private theorem tiled_square (h : Bound μ 256 X D) :
    Bound μ 128 (fun z => ‖X z‖ ^ 2) (D^2) := by
  refine Bound.of_moment (by decide) (sq_nonneg _) (h.measured.norm.pow 2) ?_ ?_
  · simp only [Real.norm_of_nonneg (sq_nonneg _),←pow_mul]
    exact h.mem.integrable_norm_pow (by decide)
  simp only [Real.norm_of_nonneg (sq_nonneg _),←pow_mul]
  exact h.moment (by decide)


theorem trim_exact (x a : ℝ) (hc : 0 < c) :
    |x-c*trim a (x/c)| = max 0 (|x|-Real.exp (10*a)*c) := by
  let t := Real.exp (10*a)
  have ht : 0 < t := Real.exp_pos _
  change |x-c*max (-t) (min t (x/c))| = max 0 (|x|-t*c)
  by_cases hu : t ≤ x/c
  · have hh := (le_div_iff₀ hc).mp hu
    rw [min_eq_left hu,max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg ((mul_pos ht hc).le.trans hh),max_eq_right (by linarith)]
    ring
  rw [min_eq_right (le_of_not_ge hu)]
  by_cases hl : x/c ≤ -t
  · have hh := (div_le_iff₀ hc).mp hl
    have hx : x ≤ 0 := by linarith only [hh,mul_pos ht hc]
    rw [max_eq_left hl,abs_of_nonpos (by linarith),abs_of_nonpos hx,max_eq_right (by linarith)]
    ring
  have hh := (le_div_iff₀ hc).mp (le_of_not_ge hl)
  have hh' := (div_le_iff₀ hc).mp (le_of_not_ge hu)
  rw [max_eq_right (le_of_not_ge hl),mul_div_cancel₀ _ hc.ne',sub_self,abs_zero,
    max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨by linarith,hh'⟩))]

theorem paid_overshoot (hx : Bound μ 256 X D) (hc : 0 < c)
    (hr : D^2 ≤ (Real.exp (10*a)*c)*r) :
    Capped μ 128 (fun z => max 0 (|X z|-Real.exp (10*a)*c)) r := by
  have hp := mul_pos (Real.exp_pos (10*a)) hc
  refine ((tiled_square hx).capped.weighted (inv_pos.mpr hp).le ?_).mono
    ((inv_mul_le_iff₀ hp).mpr hr)
  refine .of_forall fun z => ?_
  rw [Real.norm_of_nonneg (le_max_left _ _ : (0:ℝ) ≤ _),
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,←div_eq_inv_mul]
  refine max_le (by positivity) ?_
  rw [le_div_iff₀ hp]
  nlinarith only [sq_nonneg (|X z|),sq_nonneg (|X z|-Real.exp (10*a)*c)]

theorem clipped_tail [IsProbabilityMeasure μ] (hx : Bound μ 256 X D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : D*Real.exp (-T) ≤ r)
    (hG : Measurable G) (hg : G =ᵐ[μ] S.indicator (fun z => trim a (X z/c)))
    (hc : 0 < c) (hu : Capped (μ.restrict S) 128 (fun z => max 0 (|X z|-Real.exp (10*a)*c)) r) :
    Bound μ 128 (fun z => X z-c*G z) (r+r) := by
  obtain ⟨Y,hY,he⟩ := hu
  have h₁ := hY.indicator hs
  have h₂ := ((hx.short _ hp).mono hcost).indicator hs.compl
  refine (h₁.norm.add h₂.norm (by decide)).major
    (hx.measured.sub (measurable_const.mul hG).aestronglyMeasurable) ?_
  filter_upwards [hg,(ae_restrict_iff' hs).mp he] with z hz hz'
  rw [hz,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases hm : z ∈ S
  · rw [Set.indicator_of_mem hm,Set.indicator_of_mem hm,
      Set.indicator_of_not_mem (show z ∉ Sᶜ from fun h => h hm),norm_zero,add_zero,
      Real.norm_eq_abs,trim_exact _ _ hc]
    exact (le_abs_self _).trans ((hz' hm).trans (le_abs_self _))
  rw [Set.indicator_of_not_mem hm,Set.indicator_of_not_mem hm,
    Set.indicator_of_mem (show z ∈ Sᶜ from hm),norm_zero,zero_add,mul_zero,sub_zero]

end Critical.Shield.Method.Vary.Gauge.Shot
