import FixedMass.PhysicalCoarseBoxPartition

/-! Admissible equal cell and box sizes for the periodic coarse mesh.
The torus side need not be an integer multiple of the requested scale. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem exists_periodic_coarse_box_sizes {m : ℕ} (hm : 0 < m) {r ρ : ℝ} (hr : 0 < r)
    (hFit : (m : ℝ)*r ≤ 1) (hρ : 0 ≤ ρ) (hStrip : 2*(2*(ρ/r)+1) ≤ (m : ℝ)) :
    ∃ n s : ℕ, 0 < n ∧ r/2 ≤ 1/((n*m : ℕ) : ℝ) ∧ 1/((n*m : ℕ) : ℝ) ≤ r ∧
      ρ ≤ (s : ℝ)/((n*m : ℕ) : ℝ) ∧ (s : ℝ) ≤ 2*(ρ/r)+1 ∧ 2*s ≤ m ∧ ρ ≤ 1/(n : ℝ) := by
  let t := (m : ℝ)*r
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht : 0 < t := mul_pos hm₀ hr
  have ht₁ : 1 ≤ 1/t := (one_le_div ht).2 hFit
  let n := ⌈1/t⌉₊
  have hnLow : 1/t ≤ (n : ℝ) := Nat.le_ceil _
  have hnUpper : (n : ℝ) ≤ 2/t := by
    have h := (Nat.ceil_lt_add_one (zero_le_one.trans ht₁)).le
    dsimp only [n]
    have h₂ : (2 : ℝ)/t = 1/t+1/t := by ring
    exact h.trans (by rw [h₂]; exact add_le_add_left ht₁ _)
  have hn : 0 < n := by exact_mod_cast ((one_div_pos.mpr ht).trans_le hnLow)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  let N := ((n*m : ℕ) : ℝ)
  have hN₀ : 0 < N := by dsimp only [N]; exact_mod_cast Nat.mul_pos hn hm
  have hNLow : 1/r ≤ N := by
    have h := mul_le_mul_of_nonneg_right hnLow hm₀.le
    have hEq : 1/t * (m : ℝ) = 1/r := by dsimp only [t]; field_simp [hm₀.ne',hr.ne']
    rw [hEq] at h
    simpa only [N,Nat.cast_mul] using h
  have hNUpper : N ≤ 2/r := by
    have h := mul_le_mul_of_nonneg_right hnUpper hm₀.le
    have hEq : (2/t) * (m : ℝ) = 2/r := by dsimp only [t]; field_simp [hm₀.ne',hr.ne']; ring
    rw [hEq] at h
    simpa only [N,Nat.cast_mul] using h
  let s := ⌈ρ*N⌉₊
  have hs : ρ ≤ (s : ℝ)/N := (le_div_iff₀ hN₀).2 (Nat.le_ceil (ρ*N))
  have hsUpper : (s : ℝ) ≤ 2*(ρ/r)+1 := by
    refine ((Nat.ceil_lt_add_one (mul_nonneg hρ hN₀.le)).le.trans ?_)
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hNUpper hρ) 1).trans_eq ?_
    ring
  have hs₂ : 2*s ≤ m := by exact_mod_cast ((mul_le_mul_of_nonneg_left hsUpper (by norm_num : (0 : ℝ) ≤ 2)).trans hStrip)
  have hs₀ : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show s ≤ m by omega)
  refine ⟨n,s,hn,?_,?_,hs,hsUpper,hs₂,?_⟩
  · exact (le_div_iff₀ hN₀).2 (((mul_le_mul_of_nonneg_left hNUpper (by positivity)).trans_eq (by field_simp [hr.ne'])))
  · have h := mul_le_mul_of_nonneg_right hNLow hr.le
    rw [one_div,mul_comm r⁻¹ r, mul_inv_cancel₀ hr.ne'] at h
    exact (div_le_iff₀ hN₀).2 (by simpa only [mul_comm] using h)
  · refine hs.trans ((div_le_div_of_nonneg_right hs₀ hN₀.le).trans_eq ?_)
    dsimp only [N]
    push_cast
    field_simp [hn₀.ne',hm₀.ne']
    ring

end FixedMass
