import Critical.ModulationSplit

/-! Quadratic bounds with an integrable scalar majorant. This avoids
requiring measurability of a random operator in the operator norm. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modVectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modVectorTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}


structure Energy (P : ProbabilityMeasure Ω) (a : Ω → ℝ) (A : ℝ) : Prop where
  pos : 0 ≤ A
  nn : ∀ z, 0 ≤ a z
  meas : Measurable a
  int : Integrable (fun z => a z^2) (P : Measure Ω)
  bound : (∫ z, a z^2 ∂(P : Measure Ω)) ≤ A^2

variable {a b : Ω → ℝ}

theorem Energy.cross (h : Energy P a A) (k : Energy P b B) :
    Integrable (fun z => a z*b z) μ ∧ (∫ z, a z*b z ∂μ) ≤ A*B := by
  have ha := (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mpr h.int
  have hb := (memLp_two_iff_integrable_sq k.meas.aestronglyMeasurable).mpr k.int
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := a) (g := b) (.of_forall h.nn) (.of_forall k.nn) (by simpa using ha) (by simpa using hb)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hs
  exact ⟨ha.integrable_mul hb,hs.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨h.pos,h.bound⟩)
    (Real.sqrt_le_iff.mpr ⟨k.pos,k.bound⟩) (Real.sqrt_nonneg _) h.pos)⟩

theorem Energy.add (h : Energy P a A) (k : Energy P b B) :
    Energy P (fun z => a z+b z) (A+B) := by
  obtain ⟨hi,hb⟩ := h.cross k
  refine ⟨add_nonneg h.pos k.pos,fun z => add_nonneg (h.nn z) (k.nn z),h.meas.add k.meas,?_,?_⟩
  · simp_rw [add_sq,mul_assoc]
    exact (h.int.add (hi.const_mul 2)).add k.int
  · simp_rw [add_sq,mul_assoc]
    have hu : Integrable (fun z => a z^2+2*(a z*b z)) μ := h.int.add (hi.const_mul _)
    rw [integral_add hu k.int,integral_add h.int (hi.const_mul _),
      integral_const_mul]
    exact add_le_add (add_le_add h.bound (mul_le_mul_of_nonneg_left hb (by norm_num))) k.bound

theorem Energy.scale (h : Energy P a A) (hc : 0 ≤ C) :
    Energy P (fun z => C*a z) (C*A) := by
  refine ⟨mul_nonneg hc h.pos,fun z => mul_nonneg hc (h.nn z),measurable_const.mul h.meas,?_,?_⟩
  · simp only [mul_pow]; exact h.int.const_mul _
  simp only [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

def Tested (P : ProbabilityMeasure Ω) (u : Ω → H) (A : ℝ) :=
  ∃ a : Ω → ℝ, Energy P a A ∧ ∀ z, ‖u z‖ ≤ a z

variable {u v w : Ω → H}

theorem tested_of_second (h : Stay.Second μ u B) (hm : Measurable u)
    (ha : 0 ≤ A) (hb : B ≤ A^2) : Tested P u A :=
  ⟨_,⟨ha,fun z => norm_nonneg (u z),hm.norm,h.integrable,h.bound.trans hb⟩,fun _ => le_rfl⟩

theorem Tested.pos (h : Tested P u A) : 0 ≤ A := h.choose_spec.1.pos

theorem Tested.mono (h : Tested P u A) (hab : A ≤ B) : Tested P u B := by
  obtain ⟨a,ha,hu⟩ := h
  exact ⟨a,⟨ha.pos.trans hab,ha.nn,ha.meas,ha.int,
    ha.bound.trans (pow_le_pow_left₀ ha.pos hab 2)⟩,hu⟩

theorem Tested.image (h : Tested P u A) (hc : 0 ≤ C)
    (hv : ∀ z, ‖v z‖ ≤ C*‖u z‖) : Tested P v (C*A) := by
  obtain ⟨a,ha,hu⟩ := h
  exact ⟨_,ha.scale hc,fun z => (hv z).trans (mul_le_mul_of_nonneg_left (hu z) hc)⟩

theorem Tested.combine (h : Tested P u A) (k : Tested P v B)
    (hw : ∀ z, ‖w z‖ ≤ ‖u z‖+‖v z‖) : Tested P w (A+B) := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := k
  exact ⟨_,ha.add hb,fun z => (hw z).trans (add_le_add (hu z) (hv z))⟩

theorem Tested.add (h : Tested P u A) (k : Tested P v B) :
    Tested P (fun z => u z + v z) (A+B) := h.combine k fun _ => norm_add_le _ _

theorem Tested.sub (h : Tested P u A) (k : Tested P v B) :
    Tested P (fun z => u z - v z) (A+B) := h.combine k fun _ => norm_sub_le _ _

end Critical.Trajectory.FirstContact.Outer.Modulation
