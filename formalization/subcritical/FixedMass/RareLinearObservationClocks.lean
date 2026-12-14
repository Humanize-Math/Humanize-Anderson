import FixedMass.PhysicalNonlinearClockWindow

/-! The retained nonlinear lower clock is the larger microscopic
radius. The screened linear tests subtract exactly its heat time. -/

open Filter Function Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem physicalRare_relative_initialClock {L r₀ T : ℝ} (hL : 0 < L) (hr₀ : 0 < r₀) :
    (r₀*Real.exp (max 0 (T-20*Real.log L)))/(r₀*Real.exp T) =
      max (r₀/(r₀*Real.exp T)) (L^(-(20:ℝ))) := by
  have hr : 0 < r₀*Real.exp T := mul_pos hr₀ (Real.exp_pos _)
  have hLScale := physicalNonlinearPoint_screened_initialClock (r₀ := r₀) (u := T) hL
  by_cases hs : 0 ≤ T-20*Real.log L
  · have hh := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hs) hr₀.le
    rw [mul_one,hLScale] at hh
    rw [max_eq_right hs,hLScale,mul_div_cancel_right₀ _ hr.ne',max_eq_right ((div_le_iff₀ hr).mpr hh)]
  · have hh := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (le_of_not_ge hs)) hr₀.le
    rw [mul_one,hLScale] at hh
    rw [max_eq_left (le_of_not_ge hs),Real.exp_zero,mul_one,max_eq_left ((le_div_iff₀ hr).mpr hh)]

theorem tendsto_physicalRare_relative_initialRadius {I : Type*} {l : Filter I}
    (L r₀ R : I → ℝ) (hL : Tendsto L l atTop)
    (hMicro : Tendsto (fun n ↦ r₀ n/R n) l (𝓝 0)) :
    Tendsto (fun n ↦ max (r₀ n/R n) ((L n)^(-(20:ℝ)))) l (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp hL
  simpa only [max_self] using hMicro.max h

theorem exists_rare_screened_residual_heat_clock {I : Type*} {l : Filter I}
    (total delta : I → ℝ) {t : ℝ} (ht : 0 < t)
    (hTotal : ∀ i, 0 < total i) (hTotalLim : Tendsto total l (𝓝 t)) (hDeltaLim : Tendsto delta l (𝓝 0)) :
    ∃ residual : I → ℝ, (∀ i, 0 < residual i) ∧ Tendsto residual l (𝓝 t) ∧
      ∀ᶠ i in l, delta i+residual i = total i := by
  let e (i : I) := max (total i-delta i) (total i/2)
  have hEDef : ∀ᶠ i in l, e i = total i-delta i := by
    filter_upwards [hTotalLim.eventually (Ioi_mem_nhds (half_lt_self ht)),
      hDeltaLim.eventually (Iio_mem_nhds (show (0:ℝ) < t/4 by positivity))] with i hi hd
    exact max_eq_left (by linarith only [hi,hd])
  have he : Tendsto e l (𝓝 t) := by
    have h := hTotalLim.sub hDeltaLim
    rw [sub_zero] at h
    exact h.congr' (hEDef.mono fun _ hi ↦ hi.symm)
  refine ⟨e,fun i ↦ (half_pos (hTotal i)).trans_le (le_max_right _ _),he,hEDef.mono ?_⟩
  intro i hi
  rw [hi]
  ring

end FixedMass
