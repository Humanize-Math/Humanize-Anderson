import FixedMass.FlowStability
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Absorption of the short-range quadratic error in §4.2. The
running supremum is monotone and can include jump times. -/

open Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section
namespace FixedMass

theorem integral_exp_decay_le {s α : ℝ} (hα : 0 < α) :
    (∫ u in (0 : ℝ)..s, Real.exp (-α * (s - u))) ≤ α⁻¹ := by
  have hDeriv (u : ℝ) : HasDerivAt (fun v ↦ α⁻¹ * Real.exp (-α * (s - v)))
      (Real.exp (-α * (s - u))) u := by
    have h := (((hasDerivAt_const u s).sub (hasDerivAt_id u)).const_mul (-α)).exp.const_mul α⁻¹
    convert h using 1
    field_simp [hα.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hDeriv u)
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr hα.le) (Real.exp_pos _).le)

theorem meanRemainder_absorb {f : ℝ → ℝ} {S δ K C α M : ℝ} (hS : 0 ≤ S)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hα : 0 < α)
    (hSmall : C * M ≤ α / 2) (hI : IntervalIntegrable f volume 0 S)
    (hF : ∀ s ∈ Icc 0 S, 0 ≤ f s ∧ f s ≤ M)
    (hQuadI : ∀ s ∈ Icc 0 S, IntervalIntegrable
      (fun u ↦ Real.exp (-α * (s - u)) * f u ^ 2) volume 0 s)
    (hE : ∀ s ∈ Icc 0 S,
      f s ≤ δ + K * (∫ u in (0 : ℝ)..s, f u) +
        C * (∫ u in (0 : ℝ)..s, Real.exp (-α * (s - u)) * f u ^ 2)) :
    ∀ s ∈ Icc 0 S, f s ≤ 2 * δ * Real.exp (2 * K * s) := by
  let t (s : ℝ) := max 0 (min S s)
  let F (s : ℝ) := ⨆ u : Icc 0 (t s), f u.1
  have ht (s : ℝ) : t s ∈ Icc 0 S := ⟨le_max_left _ _, max_le hS (min_le_left _ _)⟩
  have ht_eq (s : ℝ) (hs : s ∈ Icc 0 S) : t s = s := by
    dsimp [t]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hB (s : ℝ) : BddAbove (range fun u : Icc 0 (t s) ↦ f u.1) :=
    ⟨M, forall_mem_range.mpr fun u ↦ (hF u.1 (Icc_subset_Icc_right (ht s).2 u.2)).2⟩
  have hFge (s u : ℝ) (hu : u ∈ Icc 0 (t s)) : f u ≤ F s := le_ciSup (hB s) ⟨u, hu⟩
  have hFM (s : ℝ) : 0 ≤ F s ∧ F s ≤ M := by
    haveI : Nonempty (Icc 0 (t s)) := ⟨⟨0, le_rfl, (ht s).1⟩⟩
    exact ⟨(hF 0 ⟨le_rfl, hS⟩).1.trans (hFge s 0 ⟨le_rfl, (ht s).1⟩),
      ciSup_le fun u ↦ (hF u.1 (Icc_subset_Icc_right (ht s).2 u.2)).2⟩
  have hMon : Monotone F := by
    intro a b hab
    haveI : Nonempty (Icc 0 (t a)) := ⟨⟨0, le_rfl, (ht a).1⟩⟩
    have htAB : t a ≤ t b := max_le_max_left _ (min_le_min_left _ hab)
    exact ciSup_le fun u ↦ hFge b u.1 (Icc_subset_Icc_right htAB u.2)
  have hFI : ∀ s, IntervalIntegrable F volume 0 s := fun _ ↦ hMon.intervalIntegrable
  have hFInt (s : ℝ) (hs : s ∈ Icc 0 S) : IntervalIntegrable f volume 0 s :=
    hI.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hS]; exact Icc_subset_Icc_right hs.2)
  have hLE (s : ℝ) (hs : s ∈ Icc 0 S) (u : ℝ) (hu : u ∈ Icc 0 s) : f u ≤ F u :=
    hFge u u ⟨hu.1, (ht_eq u ⟨hu.1, hu.2.trans hs.2⟩).ge⟩
  have hAbs (s : ℝ) (hs : s ∈ Icc 0 S) (v : ℝ) (hv : v ∈ Icc 0 s) :
      C * (∫ u in (0 : ℝ)..v, Real.exp (-α * (v - u)) * f u ^ 2) ≤ (1 / 2) * F s := by
    have hvS : v ∈ Icc 0 S := Icc_subset_Icc_right hs.2 hv
    have hCont : Continuous (fun u ↦ Real.exp (-α * (v - u))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hBound : (∫ u in (0 : ℝ)..v, Real.exp (-α * (v - u)) * f u ^ 2) ≤
        (∫ u in (0 : ℝ)..v, Real.exp (-α * (v - u))) * (F s) ^ 2 := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on hv.1 (hQuadI v hvS)
        ((hCont.mul continuous_const).intervalIntegrable _ _) (fun u hu ↦ ?_)
      have huS : u ∈ Icc 0 s := Icc_subset_Icc_right hv.2 hu
      have huTs : u ∈ Icc 0 (t s) := by rw [ht_eq s hs]; exact huS
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hF u (Icc_subset_Icc_right hs.2 huS)).1 (hFge s u huTs) 2)
        (Real.exp_pos _).le
    calc
      _ ≤ C * (α⁻¹ * (F s) ^ 2) := mul_le_mul_of_nonneg_left
        (hBound.trans (mul_le_mul_of_nonneg_right (integral_exp_decay_le hα) (sq_nonneg _))) hC
      _ = (C * F s / α) * F s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hα).2 (by
          have h := (mul_le_mul_of_nonneg_left (hFM s).2 hC).trans hSmall
          linarith only [h])) (hFM s).1
  have hEnvelope (s : ℝ) (hs : s ∈ Icc 0 S) : F s ≤ δ + K * (∫ u in (0 : ℝ)..s, F u) + (1 / 2) * F s := by
    haveI : Nonempty (Icc 0 (t s)) := ⟨⟨0, le_rfl, (ht s).1⟩⟩
    apply ciSup_le
    intro v
    have hv : v.1 ∈ Icc 0 s := by simpa only [ht_eq s hs] using v.2
    have hvS := Icc_subset_Icc_right hs.2 hv
    have hLin : (∫ u in (0 : ℝ)..v.1, f u) ≤ ∫ u in (0 : ℝ)..s, F u := by
      have hFirst := intervalIntegral.integral_mono_on hv.1 (hFInt v.1 hvS) (hFI v.1)
        (fun u hu ↦ hLE v.1 hvS u hu)
      exact hFirst.trans (intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2
        (Eventually.of_forall fun u ↦ (hFM u).1) (hFI s))
    apply (hE v.1 hvS).trans
    exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hLin hK) δ) (hAbs s hs v.1 hv)
  have hG := integral_error_le_exp hS (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hδ)
    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hK)
    (hFI S) (fun s _ ↦ (hFM s).1) (fun s hs ↦ by linarith only [hEnvelope s hs])
  intro s hs
  exact (hLE s hs s ⟨hs.1, le_rfl⟩).trans (hG s hs)

end FixedMass
