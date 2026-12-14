import FixedMass.RareFormTruncation

/-! Splitting the absolute rare profile into a bounded part and an
arbitrarily small L² tail for the fractional integration step. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 350000

theorem exists_rarePotential_bounded_small_L2_tail
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h₀ h₁ : Coordinates 4 → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ x, |h x| = h₀ x+h₁ x) ∧ (∀ x, 0 ≤ h₀ x) ∧ (∀ x, 0 ≤ h₁ x) ∧
      (∀ x, h₀ x ≤ C) ∧ MemLp h₀ 2 volume ∧ MemLp h₁ 2 volume ∧
      Real.sqrt (∫ x,(h₁ x)^2) < ε := by
  let a (n : ℕ) (x : Coordinates 4) := min |h x| (n : ℝ)
  let b (n : ℕ) (x : Coordinates 4) := |h x|-a n x
  have ha₀ (n : ℕ) (x : Coordinates 4) : 0 ≤ a n x := le_min (abs_nonneg _) (Nat.cast_nonneg _)
  have hb₀ (n : ℕ) (x : Coordinates 4) : 0 ≤ b n x := sub_nonneg.mpr (min_le_left _ _)
  have hb_le (n : ℕ) (x : Coordinates 4) : b n x ≤ |h x| := sub_le_self _ (ha₀ n x)
  have hAbs : AEStronglyMeasurable (fun x => |h x|) volume :=
    continuous_abs.comp_aestronglyMeasurable hh.aestronglyMeasurable
  have haMeas (n : ℕ) : AEStronglyMeasurable (a n) volume :=
    hAbs.inf aestronglyMeasurable_const
  have hbMeas (n : ℕ) : AEStronglyMeasurable (b n) volume :=
    hAbs.sub (haMeas n)
  have hD (n : ℕ) (x : Coordinates 4) : ‖(b n x)^2‖ ≤ (h x)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (h x)]
    exact pow_le_pow_left₀ (hb₀ n x) (hb_le n x) 2
  have hA : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => (b n x)^2) atTop (𝓝 0) := by
    refine .of_forall fun x => ?_
    obtain ⟨N,hN⟩ := exists_nat_ge |h x|
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N,fun n hn => ?_⟩)
    change (0 : ℝ) = (b n x)^2
    rw [show b n x = 0 by dsimp only [b,a]; rw [min_eq_left (hN.trans (by exact_mod_cast hn)),sub_self]]
    norm_num
  have hL : Tendsto (fun n => ∫ x,(b n x)^2) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun x => (h x)^2) (.of_forall fun n => (hbMeas n).pow 2) (.of_forall fun n => .of_forall (hD n))
      ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).1 hh) hA
  have hTail : Tendsto (fun n => Real.sqrt (∫ x,(b n x)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hL)
  obtain ⟨N,hN⟩ := (hTail.eventually (Iio_mem_nhds hε)).exists
  refine ⟨a N,b N,N,Nat.cast_nonneg _,fun x => ?_,ha₀ N,hb₀ N,fun x => min_le_right _ _,?_,?_,hN⟩
  · dsimp only [b]
    rw [add_sub_cancel]
  · refine hh.norm.mono' (haMeas N) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (ha₀ N x),Real.norm_eq_abs]
    exact min_le_left _ _
  · refine hh.norm.mono' (hbMeas N) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hb₀ N x),Real.norm_eq_abs]
    exact hb_le N x

end FixedMass
