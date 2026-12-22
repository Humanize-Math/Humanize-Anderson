import Critical.ContactClusterFar

/-! Ordered cumulants with a long argument or two separated groups. -/
noncomputable section
namespace Critical.Shield.Method.Cluster
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm Set Function
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {Q : Measure Z} [IsProbabilityMeasure Q]
  {j : ℕ} {w c A B R d : ℝ} {x y : I → UnitTorus} {T : Z → Tape j} {F : I → Tape j → ℂ}



namespace Slots

def prefactor (I : Type) [Fintype I] (A c : ℝ) :=
  cost I * Real.exp (c*A)

theorem prefactor_nonneg (I : Type) [Fintype I] (A c : ℝ) : 0 ≤ prefactor I A c :=
  mul_nonneg (cost_nonneg I) (Real.exp_pos _).le

theorem every (f : Slots F x y w (A*w) B c)
    (hw : 0 < w) (hc : 0 < c) (hB : 0 ≤ B) (ha : 0 < A)
    (hs : SpatialSplit Q T (A*w)) (ht : Measurable T)
    (a b : I) (u v : Bool) :
    let D := dist (if u then x a else y a) (if v then x b else y b)
    ‖uvOrderedCumulant Q (fun i z => F i (T z))‖ ≤
      prefactor I A c * B^(Fintype.card I) * Real.exp (-(c/span I*(D/w))) := by
  intro D
  let R := D/span I
  have hp := span_pos I
  have he : c/span I*(D/w) = c*(R/w) := by unfold R; ring
  have hn := cost_nonneg I
  rw [he,prefactor,mul_right_comm (cost I),mul_assoc]
  by_cases h : A*w ≤ R
  · have hh := f.far hw hc hB ((mul_pos ha hw).trans_le h) h hs ht a b u v
      (le_of_eq (mul_div_cancel₀ _ hp.ne'))
    exact hh.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (Real.exp_pos _).le (Real.one_le_exp_iff.mpr (by positivity))) (by positivity))
  · have hh := basic (Q := Q) hB (X := fun i z => F i (T z)) (fun i => (f.meas i).comp ht)
      (fun i z => f.bound hw hc hB i (T z))
    refine hh.trans (le_mul_of_one_le_right (by positivity) ?_)
    rw [← Real.exp_add,Real.one_le_exp_iff,← sub_eq_add_neg,sub_nonneg]
    exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hw).mpr (not_le.mp h)).le hc.le

end Slots
end Critical.Shield.Method.Cluster
