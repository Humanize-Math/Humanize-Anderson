import Critical.ModulationSparse

/-! Summing successive layers before removing the time weight. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modSumTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}


theorem sparse_zero (P : ProbabilityMeasure Ω) (ha : 0 ≤ A) :
    Sparse P (fun _ => 0) A := by
  refine ⟨ha,fun _ _ => 0,0,⟨le_rfl,measurable_const,fun _ _ => le_rfl,?_,?_⟩,
    ⟨fun _ => measurable_const,?_⟩,sq_nonneg _⟩
  · intro y; exact integrable_const _
  · intro y; simp
  · intro z f; simp

theorem Sparse.commuting (h : Sparse P X A) (hr : 0 ≤ r)
    (he : ∀ z, bracket M (X z) = 0) : SparseShifts P M X r A := by
  have ha := h.1
  refine ⟨h,?_,?_⟩
  · simp only [he]
    exact sparse_zero P (by positivity)
  · simp only [double,he,show bracket M 0 = 0 by simp [bracket]]
    exact sparse_zero P (by positivity)

theorem TestedShifts.range {n : ℕ} {Z : ℕ → Ω → Op}
    (h : ∀ j < n, TestedShifts P M f (Z j) r A) :
    TestedShifts P M f (fun z => ∑ j ∈ Finset.range n, Z j z) r (n*A) := by
  induction n with
  | zero =>
    have hz : Tested P (fun _ => 0) 0 :=
      ⟨fun _ => 0,⟨le_rfl,fun _ => le_rfl,measurable_const,integrable_const _,by simp⟩,
        fun _ => (norm_zero).le⟩
    simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul]
    constructor <;> simp only [double,bracket,zero_mul,mul_zero,sub_zero,
      ContinuousLinearMap.zero_apply] <;> exact hz
  | succ n ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))).add (h n (Nat.lt_succ_self _))

theorem unscale {u : Ω → H} {t : ℝ} (ht : 0 < t)
    (h : Tested P (fun z => (t:ℂ) • u z) A) : Tested P u (A/t) := by
  rw [div_eq_inv_mul]
  refine h.image (inv_nonneg.mpr ht.le) (fun z => ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le,inv_mul_cancel_left₀ ht.ne']

theorem bracket_scale (c : ℂ) (M N : Op) :
    bracket M (c • N) = c • bracket M N := by
  rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem TestedShifts.unscale {t : ℝ} (ht : 0 < t)
    (h : TestedShifts P M f (fun z => (t:ℂ) • X z) r A) :
    TestedShifts P M f X r (A/t) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [double,bracket_scale,ContinuousLinearMap.smul_apply] at h₁ h₂ h₃
  refine ⟨Modulation.unscale ht h₁,?_,?_⟩
  · rw [← mul_div_assoc]; exact Modulation.unscale ht h₂
  · rw [← mul_div_assoc]; exact Modulation.unscale ht h₃

end Critical.Trajectory.FirstContact.Outer.Modulation
