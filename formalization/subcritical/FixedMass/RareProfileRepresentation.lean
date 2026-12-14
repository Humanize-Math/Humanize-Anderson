import FixedMass.RareSelection
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousOn

/-! Recover the single limiting potential from bounds tested only on
the rational finite combinations used in the rare-event selection. -/

open Finset Set
open scoped BigOperators ENNReal InnerProductSpace

namespace FixedMass

private theorem rational_coordinate_sumSq_le {I : Type*} (a : I → ℝ)
    {M : ℝ} (s : Finset I)
    (h : ∀ q : s → ℚ,
      |∑ i : s, (q i : ℝ) * a i| ≤ M * Real.sqrt (∑ i : s, (q i : ℝ) ^ 2)) :
    ∑ i ∈ s, (a i) ^ 2 ≤ M ^ 2 := by
  let left (u : s → ℝ) := |∑ i : s, u i * a i|
  let right (u : s → ℝ) := M * Real.sqrt (∑ i : s, (u i) ^ 2)
  have hL : Continuous left := (continuous_finset_sum _ (fun i _ ↦
    (continuous_apply i).mul continuous_const)).abs
  have hR : Continuous right := continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_finset_sum _ (fun i _ ↦ (continuous_apply i).pow 2)))
  have hd : DenseRange (fun q : s → ℚ ↦ fun i : s ↦ (q i : ℝ)) :=
    DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)
  have hAll (u : s → ℝ) : left u ≤ right u :=
    hd.induction_on u (isClosed_le hL hR) h
  have hsum : 0 ≤ ∑ i : s, (a i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu := hAll (fun i : s ↦ a i)
  change |∑ i : s, a i * a i| ≤ M * Real.sqrt (∑ i : s, a i ^ 2) at hu
  simp_rw [← pow_two, abs_of_nonneg hsum] at hu
  have hU : (∑ i : s, (a i) ^ 2) ≤ M ^ 2 := by
    rcases hsum.eq_or_lt with hz | hp
    · rw [← hz]
      exact sq_nonneg _
    · let c := Real.sqrt (∑ i : s, (a i) ^ 2)
      have hcp : 0 < c := Real.sqrt_pos.mpr hp
      have hcs : c ^ 2 = ∑ i : s, (a i) ^ 2 := Real.sq_sqrt hsum
      change (∑ i : s, (a i) ^ 2) ≤ M * c at hu
      rw [← hcs, pow_two] at hu
      exact hcs ▸ pow_le_pow_left₀ hcp.le (le_of_mul_le_mul_right hu hcp) 2
  have hReindex := Finset.sum_attach s (fun i ↦ (a i) ^ 2)
  rw [Finset.attach_eq_univ] at hReindex
  exact hReindex ▸ hU

theorem represented_profile_from_rational_coordinates {I H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis I ℝ H) (a : I → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (s : Finset I) (q : s → ℚ),
      |∑ i : s, (q i : ℝ) * a i| ≤ M * Real.sqrt (∑ i : s, (q i : ℝ) ^ 2)) :
    ∃ f : H, ‖f‖ ≤ M ∧ ∀ i, ⟪e i, f⟫_ℝ = a i := by
  have hFin (s : Finset I) : ∑ i ∈ s, ‖a i‖ ^ (2 : ℝ≥0∞).toReal ≤ M ^ (2 : ℝ≥0∞).toReal := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      rational_coordinate_sumSq_le a s (h s)
  let v : ℓ²(I, ℝ) := ⟨a, memℓp_gen' hFin⟩
  have hV : ‖v‖ ≤ M := lp.norm_le_of_forall_sum_le (by norm_num) hM hFin
  refine ⟨e.repr.symm v, ?_, ?_⟩
  · rw [e.repr.symm.norm_map]
    exact hV
  · intro i
    rw [← HilbertBasis.repr_apply_apply, e.repr.apply_symm_apply]

end FixedMass
