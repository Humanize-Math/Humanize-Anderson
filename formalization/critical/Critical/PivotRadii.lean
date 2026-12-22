import Critical.PivotCount

/-! Rounding the reciprocal radius gives a cubical partition of the
unit torus in every block before the final test. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
set_option maxHeartbeats 320000

variable {N A B θ C L t x y g : ℝ} {j k : ℕ}


def phase (N A θ : ℝ) (i : ℕ) :=
  -A/100 - ((count N A θ:ℝ)-i)*step N A θ

def radius (N A θ : ℝ) (i : ℕ) :=
  if i < count N A θ then (⌈Real.exp (-phase N A θ i)⌉₊:ℝ)⁻¹ else Real.exp (-A/100)

theorem ceil_radius (hx : x ≤ 0) :
    Real.exp x / 2 ≤ (⌈Real.exp (-x)⌉₊:ℝ)⁻¹ ∧
    (⌈Real.exp (-x)⌉₊:ℝ)⁻¹ ≤ Real.exp x := by
  let z := Real.exp (-x)
  have hz : 1 ≤ z := Real.one_le_exp_iff.mpr (neg_nonneg.mpr hx)
  have hp := zero_lt_one.trans_le hz
  have he : Real.exp x = z⁻¹ := by unfold z;rw [← Real.exp_neg,neg_neg]
  rw [he,show z⁻¹/2 = (z*2)⁻¹ by ring]
  exact ⟨inv_anti₀ (hp.trans_le (Nat.le_ceil z)) (by linarith only [Nat.ceil_lt_add_one hp.le,hz]),
    inv_anti₀ hp (Nat.le_ceil z)⟩

namespace Fit
variable (h : Fit N A θ)
include h

theorem time_zero : phase N A θ 0 = -A + Real.log N/100 := by
  rw [phase,Nat.cast_zero,sub_zero,step,mul_div_cancel₀ _ h.blocks.ne',span]
  ring

theorem width : 0 < step N A θ :=
  (mul_pos h.power (Real.log_pos h.positive)).trans_le h.step_lo

theorem brackets (hi : j ≤ count N A θ) :
    Real.exp (phase N A θ j) / 2 ≤ radius N A θ j ∧
    radius N A θ j ≤ Real.exp (phase N A θ j) := by
  unfold radius
  split
  · have hn := zero_lt_one.trans (h.positive.trans_le h.low)
    apply ceil_radius
    unfold phase
    exact sub_nonpos.mpr ((by linarith only [hn] : -A/100 ≤ 0).trans
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi)) h.width.le))
  · rename_i he
    rw [le_antisymm hi (le_of_not_gt he),phase,sub_self,zero_mul,sub_zero]
    exact ⟨by linarith only [Real.exp_pos (-A/100)],le_rfl⟩

theorem pos (hi : j ≤ count N A θ) : 0 < radius N A θ j :=
  (half_pos (Real.exp_pos _)).trans_le (h.brackets hi).1

omit h in
theorem natural (hi : j < count N A θ) :
    ∃ k : ℕ, 0 < k ∧ radius N A θ j = (k:ℝ)⁻¹ := by
  refine ⟨⌈Real.exp (-phase N A θ j)⌉₊,?_,if_pos hi⟩
  exact Nat.ceil_pos.mpr (Real.exp_pos _)

end Fit
end Critical.Tangent.Radii
