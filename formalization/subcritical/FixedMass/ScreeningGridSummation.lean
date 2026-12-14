import FixedMass.ScreeningPeriodicGrid
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform summation of an exponential cube estimate over the actual
periodic grid, v9, §§2.3 and 9.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_unitScreeningGrid_exponential_sum_bound {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ≤ D →
      ∀ x : UnitTorus, (∑ j : Fin 4 → Fin N, Real.exp (-γ * (dist (unitScreeningGridCentre N j) x / r))) ≤ C := by
  classical
  let q := Real.exp (-γ / D)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hγ) hD)
  let s (k : ℕ) := (3 : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4 * q ^ k
  have hSeries : Summable s := by
    have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 4 (r := q)
      (by rw [Real.norm_of_nonneg hq₀.le]; exact hq₁))
    have h' := (h.mul_right q⁻¹).mul_left ((3 : ℝ) ^ 4)
    convert h' using 1
    funext k
    push_cast
    have hQ : q ^ (k + 1) * q⁻¹ = q ^ k := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hq₀.ne', mul_one]
    dsimp only [s]
    rw [mul_assoc (((k : ℝ) + 1) ^ 4), hQ, mul_assoc]
  have hNonneg (k : ℕ) : 0 ≤ s k := by dsimp [s]; positivity
  refine ⟨∑' k, s k, tsum_nonneg hNonneg, ?_⟩
  intro N hN r hr hNr x
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  let d (j : Fin 4 → Fin N) := dist (unitScreeningGridCentre N j) x
  let b (j : Fin 4 → Fin N) := ⌊(N : ℝ) * d j⌋₊
  let w (j : Fin 4 → Fin N) := Real.exp (-γ * (d j / r))
  let K := Finset.univ.sup b + 1
  have hIndex (j : Fin 4 → Fin N) : b j ∈ Finset.range K := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := b) (Finset.mem_univ j)))
  have hWeight (j : Fin 4 → Fin N) : w j ≤ q ^ b j := by
    have hLo : (b j : ℝ) ≤ (N : ℝ) * d j := Nat.floor_le (mul_nonneg hN₀.le dist_nonneg)
    have hI : ((b j : ℝ) / D) ≤ d j / r := by
      rw [div_le_div_iff₀ hD hr]
      calc
        _ ≤ ((N : ℝ) * d j) * r := mul_le_mul_of_nonneg_right hLo hr.le
        _ = d j * ((N : ℝ) * r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hNr dist_nonneg
    change Real.exp (-γ * (d j / r)) ≤ Real.exp (-γ / D) ^ b j
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hI hγ.le
    linarith only [h, show (b j : ℝ) * (-γ / D) = -(γ * ((b j : ℝ) / D)) by ring,
      show -γ * (d j / r) = -(γ * (d j / r)) by ring]
  have hNear (k : ℕ) : (Finset.univ.filter fun j ↦ b j = k).card ≤ (2 * (k + 1) + 1) ^ 4 := by
    refine (Finset.card_le_card ?_).trans (unitScreeningGrid_near_count hN (k + 1) x)
    intro j hj
    have hjk : b j = k := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (Nat.lt_floor_add_one ((N : ℝ) * d j)).le
    rw [show (⌊(N : ℝ) * d j⌋₊ : ℝ) = k from congrArg Nat.cast hjk] at h
    exact (le_div_iff₀ hN₀).mpr (by simpa only [d, Nat.cast_add, Nat.cast_one, mul_comm] using h)
  have hShell (k : ℕ) : (∑ j : Fin 4 → Fin N, if b j = k then w j else 0) ≤ s k := by
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ b j = k), q ^ k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simpa only [(Finset.mem_filter.mp hj).2] using hWeight j
      _ = ((Finset.univ.filter (fun j ↦ b j = k)).card : ℝ) * q ^ k := by simp
      _ ≤ s k := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq₀.le _)
        calc
          _ ≤ (((2 * (k + 1) + 1) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hNear k
          _ ≤ (3 : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4 := by
            push_cast
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  change (∑ j, w j) ≤ _
  calc
    _ = ∑ k ∈ Finset.range K, ∑ j : Fin 4 → Fin N, if b j = k then w j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Eq.comm (a := b j), hIndex j]
    _ ≤ ∑ k ∈ Finset.range K, s k := Finset.sum_le_sum fun k _ ↦ hShell k
    _ ≤ _ := hSeries.sum_le_tsum _ (fun k _ ↦ hNonneg k)

end FixedMass
