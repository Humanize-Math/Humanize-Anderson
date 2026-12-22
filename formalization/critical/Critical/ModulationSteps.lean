import Critical.ModulationProduct

/-! Differentiating the resolvent equation by a commutator. Both
derivatives only involve bounded operators on the physical space. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modStepsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modStepsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

section
variable {E : Type*} [Ring E] {R K U V W : E} (T : E)

theorem step_one (h : (1-V)*R = K) (hi : W*(1-V) = 1) :
    bracket T R = W*(bracket T K + bracket T V*R) := by
  have he := congrArg (bracket T) h
  rw [bracket_mul,bracket_sub,bracket_one,zero_sub,neg_mul] at he
  rw [← he,show -(bracket T V*R)+(1-V)*bracket T R+bracket T V*R = (1-V)*bracket T R by abel,
    ← mul_assoc,hi,one_mul]

theorem step_double (h : (1-V)*R = K) (hi : W*(1-V) = 1) :
    double T R = W*((double T K + double T V*R) +
      (bracket T V*bracket T R + bracket T V*bracket T R)) := by
  have he := congrArg (double T) h
  rw [double_mul,show double T (1-V) = -double T V by
        simp [double,bracket,sub_mul,mul_sub];abel,
    bracket_sub,bracket_one,zero_sub,neg_mul,neg_mul] at he
  rw [← he]
  suffices hh : (- (double T V * R) + -(bracket T V * bracket T R) +
      (-(bracket T V * bracket T R) + (1-V)*double T R) + double T V*R) +
        (bracket T V*bracket T R + bracket T V*bracket T R) = (1-V)*double T R by
    rw [hh,← mul_assoc,hi,one_mul]
  abel

theorem inverse_left (h : R*(1-U*K) = K) : (1+R*U)*(1-K*U) = 1 := by
  rw [show (1+R*U)*(1-K*U) = 1+(R*(1-U*K)-K)*U by noncomm_ring,h,sub_self,zero_mul,add_zero]

end

variable {F G : Op}

theorem op_product (hf : ‖F‖ ≤ A) (hg : ‖G‖ ≤ B) :
    ‖F*G‖ ≤ A*B :=
  (norm_mul_le _ _).trans (mul_le_mul hf hg (norm_nonneg _) ((norm_nonneg _).trans hf))

theorem op_sum (hf : ‖F‖ ≤ A) (hg : ‖G‖ ≤ B) :
    ‖F+G‖ ≤ A+B := (norm_add_le _ _).trans (add_le_add hf hg)

theorem SmoothAt.mul (h : SmoothAt M F r A) (k : SmoothAt M G r B) (hr : 0 ≤ r) :
    SmoothAt M (F*G) r (4*(A*B)) := by
  have ha := (norm_nonneg _).trans h.zero
  have hb := (norm_nonneg _).trans k.zero
  constructor
  · exact (op_product h.zero k.zero).trans (by linarith only [mul_nonneg ha hb])
  · rw [bracket_mul]
    exact (op_sum (op_product h.one k.zero) (op_product h.zero k.one)).trans
      (by linarith only [mul_nonneg hr (mul_nonneg ha hb)])
  rw [double_mul]
  have hc := op_product h.one k.one
  exact (op_sum (op_sum (op_product h.two k.zero) hc)
    (op_sum hc (op_product h.zero k.two))).trans_eq (by ring)

end Critical.Trajectory.FirstContact.Outer.Modulation
