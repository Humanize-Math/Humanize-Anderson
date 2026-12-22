import Critical.ShortRails

/-! Reduction from global operator cost to the two exterior
tails of the explicitly regularized endpoint factors. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 160000

def outside (N K : ℝ) :=
  N^(-1/50:ℝ)/(4*(K*(1+(N^(1/50:ℝ))^2)))

theorem tails {N K : ℝ} (hn : 1 ≤ N) (hk : 4 ≤ K) {X Y C V : UnitTorusOperator}
    (hx : ‖X‖ ≤ K*(1+(N^(1/50:ℝ))^2)) (hy : ‖Y‖ ≤ K*(1+(N^(1/50:ℝ))^2))
    (hv : ‖V‖ ≤ K) (hl : ‖X-X*C‖ ≤ outside N K) (hr : ‖Y-C*Y‖ ≤ outside N K) :
    (‖X-X*C‖*‖Y‖ + ‖X*C‖*‖Y-C*Y‖)*‖V‖ ≤ K*N^(-1/50:ℝ) := by
  let L := K*(1+(N^(1/50:ℝ))^2)
  have hL : 1 ≤ L :=
    (show (1:ℝ) ≤ K by linarith).trans (le_mul_of_one_le_right (by linarith)
      (le_add_of_nonneg_right (sq_nonneg _)))
  have hp := zero_lt_one.trans_le hL
  have ha := zero_lt_one.trans_le hn
  have hs : 0 ≤ outside N K := (norm_nonneg _).trans hl
  have hb : outside N K ≤ 1 := by
    change N^(-1/50:ℝ)/(4*L) ≤ 1
    rw [div_le_one (by positivity)]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)).trans (by linarith)
  have he : ‖X*C‖ ≤ 3*L := by
    have hu := norm_sub_le X (X-X*C)
    rw [sub_sub_cancel] at hu
    exact hu.trans ((add_le_add hx (hl.trans hb)).trans (show L+1 ≤ 3*L by linarith only [hL]))
  have h₁ := mul_le_mul hl hy (norm_nonneg _) hs
  have h₂ := mul_le_mul he hr (norm_nonneg _) (by positivity)
  have hc : ‖X-X*C‖*‖Y‖ + ‖X*C‖*‖Y-C*Y‖ ≤ N^(-1/50:ℝ) := by
    refine (add_le_add h₁ h₂).trans_eq ?_
    change (N^(-1/50:ℝ)/(4*L))*L + 3*L*(N^(-1/50:ℝ)/(4*L)) = _
    field_simp
    ring
  exact (mul_le_mul hc hv (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)

end Critical.ShortTest.ShortAt
