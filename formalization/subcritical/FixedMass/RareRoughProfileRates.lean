import FixedMass.PhysicalRoughPolyGeometry

/-! The enclosing windows grow quadratically with the reverse scale
index. Their exponential tails are smaller than any fixed power of
the relative radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem rareRoughProfile_window_log_le {η P q : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hP : 0 < P)
    (hq : 0 < q) (hq₁ : q ≤ 1) (j : ℕ) (hScale : P*q^j ≤ η) :
    0 ≤ physicalRoughPolyLog η (((j:ℝ)+1)^2+η) ∧
    physicalRoughPolyLog η (((j:ℝ)+1)^2+η) ≤
      (5+|Real.log P|+|Real.log q|)*((j:ℝ)+1)^2 := by
  let J := (j:ℝ)+1
  have hJ : 1 ≤ J := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hJ2 : 1 ≤ J^2 := one_le_pow₀ hJ
  have hLogη : Real.log η ≤ 0 := Real.log_nonpos hη.le hη₁
  have hLogScale := Real.log_le_log (mul_pos hP (pow_pos hq _)) hScale
  rw [Real.log_mul hP.ne' (pow_ne_zero _ hq.ne'),Real.log_pow] at hLogScale
  have hLogq : Real.log q ≤ 0 := Real.log_nonpos hq.le hq₁
  have hηB : |Real.log η| ≤ |Real.log P|+(j:ℝ)*|Real.log q| := by
    rw [abs_of_nonpos hLogη,abs_of_nonpos hLogq]
    linarith only [hLogScale,neg_le_abs (Real.log P)]
  have hW : 1 ≤ 2+(J^2+η) := by linarith only [hJ2,hη.le]
  have hWlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hW)
  have hx : (j:ℝ) ≤ J^2 := by
    have hh := le_mul_of_one_le_right hJ₀ hJ
    rw [← pow_two] at hh
    dsimp only [J] at hh ⊢
    linarith only [hh]
  refine ⟨by
    change 0 ≤ 1+|Real.log η|+Real.log (2+(J^2+η))
    linarith only [abs_nonneg (Real.log η),Real.log_nonneg hW],?_⟩
  change 1+|Real.log η|+Real.log (2+(J^2+η)) ≤ (5+|Real.log P|+|Real.log q|)*J^2
  have hp := mul_le_mul_of_nonneg_right hJ2 (abs_nonneg (Real.log P))
  have hq' := mul_le_mul_of_nonneg_right hx (abs_nonneg (Real.log q))
  simp only [add_mul]
  nlinarith only [hηB,hWlog,hp,hq',hJ2,hη₁]

theorem rareRoughProfile_window_exp_le {η P q c ω : ℝ} (hη : 0 < η) (hP : 0 < P)
    (hq : 0 < q) (hc : 0 < c) (hω : 0 ≤ ω) (j : ℕ) (hScale : P*q^j ≤ η) :
    Real.exp (-(c*((j:ℝ)+1)^2)) ≤
      (Real.exp ((ω*Real.log q)^2/(4*c))/P^ω)*η^ω := by
  let J := (j:ℝ)+1
  let b := ω*Real.log q
  have hLogq : Real.log q ≤ 0 ∨ 0 ≤ Real.log q := le_total _ _
  have hR : Real.exp ((j:ℝ)*b) = (q^j)^ω := by
    rw [Real.rpow_def_of_pos (pow_pos hq _),Real.log_pow]
    congr 1
    dsimp only [b]
    ring
  have hη' : (P*q^j)^ω ≤ η^ω := Real.rpow_le_rpow (mul_nonneg hP.le (pow_nonneg hq.le _)) hScale hω
  have hDen : 0 < P^ω := Real.rpow_pos_of_pos hP _
  have hB (h : b ≤ 0) : -(c*J^2) ≤ b*(j:ℝ)+b^2/(4*c) := by
    have hs := sq_nonneg (2*c*J+b)
    have h₁ : -(c*J^2) ≤ b*J+b^2/(4*c) := by
      have hh : -(c*J^2)-b*J ≤ b^2/(4*c) :=
        (le_div_iff₀ (show 0 < 4*c by positivity)).mpr (by nlinarith only [hs])
      linarith only [hh]
    exact h₁.trans (add_le_add_right (by dsimp only [J]; linarith only [h]) _)
  have hE : -(c*J^2) ≤ (j:ℝ)*b+b^2/(4*c) := by
    rcases hLogq with h | h
    · simpa only [mul_comm (j:ℝ)] using hB (mul_nonpos_of_nonneg_of_nonpos hω h)
    · have hJ : 0 ≤ (j:ℝ)*b := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hω h)
      have hd : 0 ≤ b^2/(4*c) := by positivity
      exact (neg_nonpos.mpr (mul_nonneg hc.le (sq_nonneg _))).trans (add_nonneg hJ hd)
  calc
    _ ≤ Real.exp ((j:ℝ)*b+b^2/(4*c)) := Real.exp_le_exp.mpr hE
    _ = (Real.exp (b^2/(4*c))/P^ω)*(P*q^j)^ω := by
      rw [Real.exp_add,hR,Real.mul_rpow hP.le (pow_nonneg hq.le _)]
      field_simp [hDen.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hη' (by positivity)

end FixedMass
