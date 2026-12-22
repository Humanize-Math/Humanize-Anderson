import Critical.ResidualRules

/-! No cancellation across insertion levels is needed for
fourth moments. The same test may be used for all of them. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseSumTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual

theorem fourth_sum {n : ℕ} {V : ℕ → Ω → H}
    (hm : ∀ j < n, Measurable (V j)) (hv : ∀ j < n, Fourth P (V j) A) :
    Fourth P (fun z => ∑ j ∈ Finset.range n, V j z) ((n:ℝ)^2*A) := by
  have he : Modulation.Energy P (fun z => ∑ j ∈ Finset.range n, ‖V j z‖^2) (n*A) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul]
      exact ⟨le_rfl,fun _ => le_rfl,measurable_const,integrable_const _,by simp⟩
    | succ n ih =>
      simp only [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
      exact (ih (fun j hj => hm j (Nat.lt_succ_of_lt hj))
        (fun j hj => hv j (Nat.lt_succ_of_lt hj))).add (hv n (Nat.lt_succ_self _))
  have hi := Finset.measurable_sum (Finset.range n) (fun j hj => hm j (Finset.mem_range.mp hj))
  refine fourth_of (he.scale (Nat.cast_nonneg n)) hi ?_ (by rw [sq,mul_assoc])
  intro z
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ))
    (fun j => ‖V j z‖)

theorem fourth_const (P : ProbabilityMeasure Ω) (u : H) :
    Fourth P (fun _ => u) (‖u‖^2) :=
  ⟨sq_nonneg _,fun _ => sq_nonneg _,measurable_const,integrable_const _,by simp⟩

theorem energy_pair {V : Ω → H} {C : ℝ} (h : Fourth P U A) (hv : Fourth P V B)
    (hc : 0 ≤ C) (he : A*B ≤ C^2) :
    Modulation.Energy P (fun z => ‖U z‖*‖V z‖) C := by
  have hm : Measurable (fun z => ‖U z‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h.meas.sqrt
  have hn : Measurable (fun z => ‖V z‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hv.meas.sqrt
  have hh := Modulation.Energy.cross h hv
  refine ⟨hc,fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _),hm.mul hn,?_,?_⟩
  · simp only [mul_pow];exact hh.1
  · simp only [mul_pow];exact hh.2.trans he

end Residual

end Critical.Trajectory.FirstContact.Outer
