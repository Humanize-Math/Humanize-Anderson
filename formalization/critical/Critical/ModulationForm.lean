import Critical.ModulationInverse

/-! Quadratic tests for the three factors occurring in the trial
identity. The screened inverse is only differentiated on the right. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modFormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modFormTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

variable {V U : Ω → Op} {Z K : Op} {a b d t p : ℝ}

theorem tested_unit (P : ProbabilityMeasure Ω) (M : Op) (f : H)
    (hf : ‖f‖ ≤ 1) (hr : 0 ≤ r) :
    TestedShifts P M f (fun _ => 1) r 1 := by
  have he (v : H) (hv : ‖v‖ ≤ 1) : Tested P (fun _ => v) 1 :=
    ⟨fun _ => 1,⟨zero_le_one,fun _ => zero_le_one,measurable_const,integrable_const _,by simp⟩,
      fun _ => hv⟩
  have hz (c : ℝ) (hc : 0 ≤ c) : Tested P (fun _ => 0) c :=
    ⟨fun _ => 0,⟨hc,fun _ => le_rfl,measurable_const,integrable_const _,by simp [sq_nonneg]⟩,
     fun _ => (norm_zero).le⟩
  refine ⟨he f hf,?_,?_⟩
  · simp only [bracket_one,ContinuousLinearMap.zero_apply]; exact hz _ (by positivity)
  · simp only [double,bracket_one,show bracket M 0 = 0 by simp [bracket],
      ContinuousLinearMap.zero_apply]; exact hz _ (by positivity)

structure TrialBounds (P : ProbabilityMeasure Ω) (M : Op) (f : H)
    (K D : Op) (Y U : Ω → Op) (r v a b : ℝ) : Prop where
  wave : TestedShifts P M f (fun z => K*Y z) r v
  insertion : TestedShifts P M f (fun z => (U z-Y z+D)*(1+K*Y z)) r a
  repeated : TestedShifts P M f (fun z => Y z*(K*Y z)) r b

variable {v : ℝ}

def defectPrice (v a b d : ℝ) := a+4*(d*(1+v))+b

theorem TrialBounds.prices (h : TrialBounds P M f K Z Y U r v a b)
    (hf : ‖f‖ ≤ 1) (hr : 0 ≤ r) (hz : SmoothAt M Z r d) :
    TestedShifts P M f (fun z => 1+K*Y z) r (1+v) ∧
    TestedShifts P M f (fun z => U z*(1+K*Y z)-Y z) r (defectPrice v a b d) := by
  have ht := (tested_unit P M f hf hr).add h.wave
  have hd := ht.left (X := fun _ => Z) (fun _ => hz) hr ((norm_nonneg _).trans hz.zero)
  refine ⟨ht,?_⟩
  have he : (fun z => U z*(1+K*Y z)-Y z) =
      fun z => ((U z-Y z+Z)*(1+K*Y z)-Z*(1+K*Y z))+Y z*(K*Y z) := by
    funext z
    rw [add_mul,sub_mul,add_sub_cancel_right,mul_add (Y z),mul_one]
    abel
  rw [he]
  exact (h.insertion.sub hd).add h.repeated

end Critical.Trajectory.FirstContact.Outer.Modulation
