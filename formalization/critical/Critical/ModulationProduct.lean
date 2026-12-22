import Critical.ModulationPair

/-! A product estimate for correlated operators. Only the six actions
that occur in the Leibniz identities need to be tested. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modProductFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modProductTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}


theorem TestedShifts.add (h : TestedShifts P M f X r A) (k : TestedShifts P M f Y r B) :
    TestedShifts P M f (fun z => X z + Y z) r (A+B) := by
  constructor
  · exact h.zero.add k.zero
  · simp only [bracket_add,mul_add]; exact h.one.add k.one
  · simp only [double,bracket_add,mul_add]; exact h.two.add k.two

theorem TestedShifts.sub (h : TestedShifts P M f X r A) (k : TestedShifts P M f Y r B) :
    TestedShifts P M f (fun z => X z - Y z) r (A+B) := by
  constructor
  · exact h.zero.sub k.zero
  · simp only [bracket_sub,mul_add]; exact h.one.sub k.one
  · simp only [double,bracket_sub,mul_add]; exact h.two.sub k.two

theorem TestedShifts.mono (h : TestedShifts P M f X r A) (hr : 0 ≤ r) (ha : A ≤ B) :
    TestedShifts P M f X r B :=
  ⟨h.zero.mono ha,h.one.mono (mul_le_mul_of_nonneg_left ha hr),
    h.two.mono (mul_le_mul_of_nonneg_left ha (sq_nonneg _))⟩

theorem TestedShifts.product (hr : 0 ≤ r)
    (h₀ : Tested P (fun z => X z (Y z f)) A)
    (h₁ : Tested P (fun z => bracket M (X z) (Y z f)) (r*A))
    (h₂ : Tested P (fun z => X z (bracket M (Y z) f)) (r*A))
    (h₃ : Tested P (fun z => double M (X z) (Y z f)) (r^2*A))
    (h₄ : Tested P (fun z => bracket M (X z) (bracket M (Y z) f)) (r^2*A))
    (h₅ : Tested P (fun z => X z (double M (Y z) f)) (r^2*A)) :
    TestedShifts P M f (fun z => X z * Y z) r (4*A) := by
  have ha := h₀.pos
  constructor
  · exact h₀.mono (by linarith only [ha])
  · simp only [bracket_mul,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
    exact (h₁.add h₂).mono (by linarith only [mul_nonneg hr ha])
  · simp only [double_mul,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
    exact ((h₃.add h₄).add (h₄.add h₅)).mono (by linarith only)

structure SmoothAt (M T : Op) (r A : ℝ) : Prop where
  zero : ‖T‖ ≤ A
  one : ‖bracket M T‖ ≤ r*A
  two : ‖double M T‖ ≤ r^2*A

theorem TestedShifts.left (h : TestedShifts P M f Y r B)
    (k : ∀ z, SmoothAt M (X z) r A) (hr : 0 ≤ r) (ha : 0 ≤ A) :
    TestedShifts P M f (fun z => X z * Y z) r (4*(A*B)) := by
  have hh {T : Ω → Op} {C D : ℝ} {u : Ω → H} (hc : 0 ≤ C) (ht : ∀ z, ‖T z‖ ≤ C)
      (hu : Tested P u D) : Tested P (fun z => T z (u z)) (C*D) :=
    hu.image hc fun z => ((T z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ht z) (norm_nonneg _))
  have h₀ := fun z => (k z).zero
  have h₁ := fun z => (k z).one
  have h₂ := fun z => (k z).two
  refine TestedShifts.product hr (hh ha h₀ h.zero) ?_ ?_ ?_ ?_ ?_
  · convert hh (mul_nonneg hr ha) h₁ h.zero using 1; ring
  · convert hh ha h₀ h.one using 1; ring
  · convert hh (mul_nonneg (sq_nonneg r) ha) h₂ h.zero using 1; ring
  · convert hh (mul_nonneg hr ha) h₁ h.one using 1; ring
  · convert hh ha h₀ h.two using 1; ring

end Critical.Trajectory.FirstContact.Outer.Modulation
