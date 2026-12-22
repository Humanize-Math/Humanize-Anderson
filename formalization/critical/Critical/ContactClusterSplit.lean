import Critical.ContactClusterBasic

/-! Ordered cumulants with two separated groups. -/
noncomputable section
namespace Critical.Shield.Method.Cluster
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm Set Function
open scoped FixedMass NNReal ENNReal Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {Q : Measure Z} [IsProbabilityMeasure Q]
  {j : ℕ} {w c A B R d : ℝ} {x y : I → UnitTorus} {T : Z → Tape j} {F : I → Tape j → ℂ}

theorem separated {E : ℝ} (hB : 0 ≤ B) (he : 0 ≤ E) (hu : E ≤ 1) (hr : 0 < R)
    (hd : d ≤ R) (hs : SpatialSplit Q T d) (ht : Measurable T)
    (hm : ∀ i, Measurable (F i)) (hh : ∀ i z, ‖F i z‖ ≤ B)
    (hl : ∀ i z t, matchOn j z t (x i) R → ‖F i z - F i t‖ ≤ B*E)
    (L : Finset I) (ha : L.Nonempty) (hb : ∃ b, b ∉ L)
    (hg : ∀ a ∈ L, ∀ b ∉ L, 8*R ≤ dist (x a) (x b)) :
    ‖uvOrderedCumulant Q (fun i z => F i (T z))‖ ≤ cost I*B^(Fintype.card I)*E := by
  let X (i : I) (z : Z) := F i (T z)
  let Y (i : I) (z : Z) := F i (Alarm.splice (x i) R R (T z))
  have hm' (i : I) : Measurable (Y i) :=
    (hm i).comp ((Alarm.measurable_splice _ _ _).comp ht)
  have he' (i : I) (z : Z) : ‖(X i-Y i) z‖ ≤ B*E :=
    hl i _ _ (Alarm.splice_inner hr (T z))
  have hx := norm_uvOrderedCumulant_le_of_indepFun_approximation X Y
    (fun i => (hm i).comp ht) hm'
    (fun i _ => MemLp.of_bound (hm' i).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hh i _)) L ha hb (hs L x hr hd hg F hm)
    (mul_nonneg hB he) (mul_le_of_le_one_right hB hu)
    (fun i => lp (f := Y i) fun _ => hh i _) (fun i => lp (he' i))
  have hcard : Fintype.card I - 1 + 1 = Fintype.card I :=
    Nat.sub_add_cancel (Finset.card_pos.mpr ha |>.trans_le (Finset.card_le_univ _))
  have hp : B*E*B^(Fintype.card I - 1) = B^(Fintype.card I)*E := by
    conv_rhs => lhs; rhs; rw [← hcard]
    rw [pow_succ]
    ring
  rw [hp,← mul_assoc,← mul_assoc] at hx
  refine hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (by positivity)) he)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (cumulantWeightSum_nonneg _)

end Critical.Shield.Method.Cluster
