import Critical.CollarClear
import Critical.SeedPaint

/-! A fixed cut-off independent cap on the line length. This
absorbs the microscopic mismatch between the heat radius and ε. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed

def ratio (L B : ℝ) := 16*Real.exp 2*(L+B+1)

theorem ratio_pos {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) : 0 < ratio L B := by
  unfold ratio
  positivity

theorem floor_ratio {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (i : Cutoff) :
    i.ε^2 ≤ ratio L B*(micro L B i/2) := by
  have he : i.ε^2 = Real.exp (-(2*i.length)) := by
    rw [Real.exp_neg,← inv_sq,one_div,inv_inv]
  rw [he]
  refine le_trans (b := Real.exp (2 + -2*((⌊i.length⌋₊:ℝ)+1)))
    (Real.exp_le_exp.mpr (by linarith only [Nat.floor_le i.length_pos.le])) ?_
  rw [Real.exp_add,ratio,micro]
  have h : 0 < L+B+1 := by positivity
  exact le_of_eq (by field_simp; ring)

theorem margin {L B t h : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (i : Cutoff)
    (ht : micro L B i ≤ t) (hh : 0 < h) (he : h ≤ (B/2)/ratio L B) :
    h*((Real.sqrt (t/2))^2)⁻¹ ≤ (B/2)/i.ε^2 := by
  have hp := ratio_pos hl hb
  have hs := half_pos ((micro_pos hl hb i).trans_le ht)
  have hc := (floor_ratio hl hb i).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2)) hp.le)
  rw [Real.sq_sqrt hs.le,← div_eq_mul_inv,div_le_div_iff₀ hs (sq_pos_of_pos i.positive)]
  refine (mul_le_mul_of_nonneg_left hc hh.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp he) hs.le

end Critical.Collar
