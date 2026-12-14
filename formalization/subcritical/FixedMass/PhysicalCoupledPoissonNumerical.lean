import FixedMass.PhysicalCoupledDiluteCountLaw
import FixedMass.PoissonScoreBudget

/-! Polynomial prefactors in the Poisson contour comparison and the
finite-schedule Poisson moment budget. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass NNReal

namespace FixedMass
noncomputable section

theorem physicalPrefixDilutedRate_le {n : ℕ} (q : Fin (n+1) → ScreeningRadius)
    {L : ℝ} (w : ℝ≥0) (hw : w ≤ 1) {r₀ : ℝ} (hr : 0 < r₀) (hR : ∀ i, r₀ ≤ (q i).radius)
    (i : Fin (n+1)) :
    (physicalPrefixDilutedRate q L w i : ℝ) ≤ L^2*r₀⁻¹^4 := by
  have h (i : Fin (n+1)) : ((q i).poissonRate L : ℝ) ≤ L^2*r₀⁻¹^4 := by
    change L^2*(q i).radius⁻¹^4 ≤ L^2*r₀⁻¹^4
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (q i).radius_pos.le)
      ((inv_le_inv₀ (q i).radius_pos hr).mpr (hR i)) _) (sq_nonneg _)
  refine Fin.lastCases ?_ (fun u ↦ ?_) i
  · rw [physicalPrefixDilutedRate,Fin.snoc_last,NNReal.coe_mul]
    exact (mul_le_of_le_one_left ((q (Fin.last n)).poissonRate L).coe_nonneg (by exact_mod_cast hw)).trans (h _)
  · simpa only [physicalPrefixDilutedRate,Fin.snoc_castSucc] using h u.castSucc

theorem sum_dilutedRates_bound {n : ℕ} (ν : Fin n → ℝ≥0) {L C D : ℝ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hn : (n : ℝ) ≤ C*L) (hRate : ∀ i, (ν i : ℝ) ≤ D*L^2*Real.exp (4*L)) :
    (∑ i, (ν i : ℝ)) ≤ C*D*L^3*Real.exp (4*L) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  calc
    _ ≤ ∑ _ : Fin n, D*L^2*Real.exp (4*L) := Finset.sum_le_sum fun i _ ↦ hRate i
    _ = (n : ℝ)*(D*L^2*Real.exp (4*L)) := by simp
    _ ≤ (C*L)*(D*L^2*Real.exp (4*L)) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

theorem sum_dilutedRates_sq_bound {n : ℕ} (ν : Fin n → ℝ≥0) {L C D : ℝ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hn : (n : ℝ) ≤ C*L) (hRate : ∀ i, (ν i : ℝ) ≤ D*L^2*Real.exp (4*L)) :
    (n : ℝ)*∑ i, ((ν i : ℝ)^2+ν i) ≤ C^2*(D^2+D)*L^6*Real.exp (8*L) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hE : 1 ≤ L^2*Real.exp (4*L) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hL) (Real.one_le_exp (by positivity))
  have hAtom (i : Fin n) : (ν i : ℝ)^2+ν i ≤ (D^2+D)*L^4*Real.exp (8*L) := by
    let M := L^2*Real.exp (4*L)
    have h₀ : (ν i : ℝ) ≤ D*M := (hRate i).trans_eq (by unfold M; ring)
    have hSq := pow_le_pow_left₀ (ν i).coe_nonneg h₀ 2
    have hM : M ≤ M^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (zero_le_one.trans hE) hE
    have hPlus := add_le_add hSq (h₀.trans (mul_le_mul_of_nonneg_left hM hD))
    have hEq : M^2 = L^4*Real.exp (8*L) := by
      unfold M
      rw [mul_pow,← Real.exp_nat_mul]
      congr 1 <;> ring
    exact hPlus.trans_eq (by rw [mul_pow,hEq]; ring)
  calc
    _ ≤ (n : ℝ)*∑ _ : Fin n, (D^2+D)*L^4*Real.exp (8*L) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hAtom i) (by positivity)
    _ = (n : ℝ)^2*((D^2+D)*L^4*Real.exp (8*L)) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ (C*L)^2*((D^2+D)*L^4*Real.exp (8*L)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn _) (by positivity)
    _ = _ := by ring

end
end FixedMass
