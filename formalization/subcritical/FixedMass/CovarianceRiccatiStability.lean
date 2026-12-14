import FixedMass.FlowStability

/-! Integrated stability of the physical covariance equation.
The accumulated defect can include screening jumps. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem covariance_riccati_stability {b q : ℝ → ℂ} {S κ M D : ℝ}
    (hS : 0 ≤ S) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hBound : ∀ s ∈ Icc 0 S, ‖b s‖ ≤ M ∧ ‖q s‖ ≤ M)
    (hI : IntervalIntegrable (fun s ↦ ‖b s-q s‖) volume 0 S)
    (hb : IntervalIntegrable (fun s ↦ (κ : ℂ)*(b s)^2) volume 0 S)
    (hq : IntervalIntegrable (fun s ↦ (κ : ℂ)*(q s)^2) volume 0 S)
    (hApprox : ∀ s ∈ Icc 0 S, ‖b s-b 0-(∫ u in (0 : ℝ)..s,(κ : ℂ)*(b u)^2)‖ ≤ D)
    (hExact : ∀ s ∈ Icc 0 S, q s = q 0+(∫ u in (0 : ℝ)..s,(κ : ℂ)*(q u)^2)) :
    ∀ s ∈ Icc 0 S, ‖b s-q s‖ ≤ (D+‖b 0-q 0‖)*Real.exp ((2*κ*M)*s) := by
  have hr {u : ℝ} (hu : u ∈ Icc 0 S) :
      ‖(κ : ℂ)*(b u)^2-(κ : ℂ)*(q u)^2‖ ≤ (2*κ*M)*‖b u-q u‖ := by
    rw [show (κ : ℂ)*(b u)^2-(κ : ℂ)*(q u)^2 = (κ : ℂ)*(b u+q u)*(b u-q u) by ring,
      norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hκ]
    have h : ‖b u+q u‖ ≤ 2*M :=
      (norm_add_le (b u) (q u)).trans ((add_le_add (hBound u hu).1 (hBound u hu).2).trans_eq (by ring))
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h hκ).trans_eq (by ring)) (norm_nonneg _)
  refine integral_error_le_exp hS (add_nonneg hD (norm_nonneg _)) (by positivity) hI
    (fun s _ ↦ norm_nonneg _) ?_
  intro s hs
  have hSet : uIcc (0 : ℝ) s ⊆ uIcc 0 S := by
    rw [uIcc_of_le hs.1,uIcc_of_le hS]
    exact Icc_subset_Icc_right hs.2
  let Δ (u : ℝ) := (κ : ℂ)*(b u)^2-(κ : ℂ)*(q u)^2
  have hΔI : IntervalIntegrable Δ volume 0 s := (hb.sub hq).mono_set hSet
  have hExact' : b s-q s = (b s-b 0-(∫ u in (0 : ℝ)..s,(κ : ℂ)*(b u)^2))+
      (b 0-q 0)+(∫ u in (0 : ℝ)..s,Δ u) := by
    have hq' := hExact s hs
    change _ = _+_+(∫ u in (0 : ℝ)..s,(κ : ℂ)*(b u)^2-(κ : ℂ)*(q u)^2)
    rw [intervalIntegral.integral_sub (hb.mono_set hSet) (hq.mono_set hSet),hq']
    ring
  have hNorm := (intervalIntegral.norm_integral_le_integral_norm hs.1 (f := Δ)).trans
    (intervalIntegral.integral_mono_on hs.1 hΔI.norm ((hI.mono_set hSet).const_mul _) fun u hu ↦
      hr (Icc_subset_Icc_right hs.2 hu))
  rw [intervalIntegral.integral_const_mul] at hNorm
  have hh := (norm_add_le ((b s-b 0-(∫ u in (0 : ℝ)..s,(κ : ℂ)*(b u)^2))+(b 0-q 0))
    (∫ u in (0 : ℝ)..s,Δ u)).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add_right (hApprox s hs) _)) hNorm)
  rwa [hExact']

end FixedMass
