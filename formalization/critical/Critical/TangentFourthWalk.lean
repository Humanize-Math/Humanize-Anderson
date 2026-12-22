import Critical.LoopAxis
import Critical.TangentFourthShape

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthWalkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

def steps (k : I) := ∑ i, (k i).natAbs

def Small (k : I) : Prop := ∃ i : Fin 4, k = axis i ∨ k = -axis i

theorem Small.neg {k : I} (h : Small k) : Small (-k) := by
  obtain ⟨i,rfl|rfl⟩ := h
  · exact ⟨i,Or.inr rfl⟩
  · exact ⟨i,Or.inl (neg_neg _)⟩

theorem steps_neg (k : I) : steps (-k) = steps k := by simp [steps]

theorem steps_zero {k : I} (hk : steps k = 0) : k = 0 := by
  funext i
  have hh : (k i).natAbs ≤ steps k :=
    Finset.single_le_sum (f := fun i => (k i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  change k i = 0
  omega

theorem Small.steps_eq {k : I} (h : Small k) : steps k = 1 := by
  obtain ⟨i,rfl|rfl⟩ := h
  · simp [steps,axis,Pi.single_apply,apply_ite Int.natAbs]
  · rw [steps_neg]; simp [steps,axis,Pi.single_apply,apply_ite Int.natAbs]

theorem predecessor (k : I) (hk : k ≠ 0) :
    ∃ a : I, Small a ∧ ∃ l : I, k = l+a ∧ steps k = steps l + 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  let a := if 0 < k i then axis i else -axis i
  have ha : Small a := by
    refine ⟨i,?_⟩
    unfold a
    split <;> simp
  have he (j : Fin 4) : (k j).natAbs = ((k-a) j).natAbs + if j=i then 1 else 0 := by
    by_cases hj : j=i
    · subst j
      simp only [Pi.sub_apply,a,axis,Pi.neg_apply,ite_apply,Pi.single_eq_same,if_true]
      split <;> omega
    · simp [a,axis,ite_apply,Pi.single_apply,hj]
  refine ⟨a,ha,k-a,(sub_add_cancel _ _).symm,?_⟩
  unfold steps
  conv_lhs => arg 2;ext j;rw [he j]
  simp [Finset.sum_add_distrib]

theorem steps_subadd (k l : I) : steps (k+l) ≤ steps k + steps l := by
  simp only [steps,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Int.natAbs_add_le _ _

theorem cost_steps (k : I) : cost k = 2*Real.pi*(steps k:ℝ) := by
  change (∑ i, 2 * Real.pi * |(k i : ℝ)|) = _
  simp [steps,Finset.mul_sum,Int.cast_natAbs,Int.cast_abs]

theorem cost_bound (k : I) : cost k ≤ 8*(steps k:ℝ) := by
  rw [cost_steps]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_le_four]) (Nat.cast_nonneg _)

theorem steps_le (k : I) : (steps k:ℝ) ≤ Real.sqrt (frequency k) := by
  have h := cost_le k
  rw [cost_steps] at h
  linarith only [h,mul_le_mul_of_nonneg_right Real.two_le_pi (Nat.cast_nonneg (α := ℝ) (steps k))]

end Critical.TwoLoop.Return.Difference.Fourth

