import Critical.ContactFourier
import Critical.AlarmMassGenerator

/-! Continuity of the dimensionless constant mode, on any closed
arc of frozen decisions. The bound used in dominated convergence
may depend on the cutoff. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Shield.Alarm.Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 470000

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : HeatSymbol) (b : Modes.Sample Z)
    (Q : ProbabilityMeasure Z)

def arcPotential (x : ℝ) (z : Z) :=
  effectivePotential (green a (radiusTime x)) (-(b.V z))

def arcEntry (x : ℝ) (z : Z) :=
  let e := torusOperatorMode 1 (0 : Grid 4)
  ⟪e,arcPotential a b x z e⟫_ℂ

def arcMean (x : ℝ) :=
  ((radiusTime x:ℂ) * ∫ z, arcEntry a b x z ∂(Q : Measure Z)).re

namespace Contact
variable (y : Contact Z δ)

theorem green_eq : green y.a (radiusTime (-y.s)) = y.a.shortGreen y.s := by
  rw [Shield.Alarm.Mass.green,radiusTime,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg]

theorem arc_field (z : Z) : arcPotential y.a y.b (-y.s) z = y.field z := by
  rw [arcPotential,y.green_eq,y.field_eq]

theorem arc_scalar : arcMean y.a y.b Q (-y.s) = (y.mean Q 0 0).re := by
  simp only [arcMean,arcEntry,y.arc_field,mean,fieldEntry,integral_const_mul]
  rfl

theorem arc_reg (z : Z) : ContinuousAt (fun x => arcPotential y.a y.b x z) (-y.s) := by
  have hh := (Shield.Alarm.Mass.frozen y.frozen_free (y.inverse z) (y.screened_add z)).1
  rw [← y.green_eq] at hh
  exact (effective_potential_derivative (deriv_green y.a (-y.s)) hh).continuousAt

theorem arc_meas : Measurable (arcEntry y.a y.b (-y.s)) := by
  let e := torusOperatorMode 1 (0 : Grid 4)
  have hm := measurable_operator_apply_random y.G
    (fun u => y.measurable.apply_continuousLinearMap u) (y.b.meas e)
  have hu := (y.b.meas e).neg.add (measurable_operator_apply_random y.b.V y.b.meas hm)
  change Measurable (fun z => ⟪e,arcPotential y.a y.b (-y.s) z e⟫_ℂ)
  simp only [y.arc_field]
  exact (innerSL ℂ e).measurable.comp hu

theorem arc_bound {C t : ℝ} (hb : 0 ≤ C) (ht : y.S ≤ t) (z : Z) (hu : ‖y.b.V z‖ ≤ C) :
    ‖arcEntry y.a y.b (-y.s) z‖ ≤
      ‖torusOperatorMode 1 (0 : Grid 4)‖ * ((C+C*(t/δ)*C)*‖torusOperatorMode 1 (0 : Grid 4)‖) := by
  have hg := (y.solve z).choose_spec.2.trans (div_le_div_of_nonneg_right ht y.pos.le)
  have hh : ‖y.field z‖ ≤ C+C*(t/δ)*C := by
    refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hu)
      ((norm_mul_le _ _).trans ?_))
    exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hu hg (norm_nonneg _) hb)) hu
      (norm_nonneg _) (mul_nonneg hb (div_nonneg (y.positive.le.trans ht) y.pos.le))
  simp only [arcEntry,y.arc_field]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((y.field z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) (norm_nonneg _))

end Contact

theorem continuous_arcMean {C t : ℝ} {I : Set ℝ}
    (hb : 0 ≤ C) (hu : ∀ z, ‖b.V z‖ ≤ C) (ht : ∀ x ∈ I, radiusTime x ≤ t)
    (hy : ∀ x ∈ I, ∃ y : Contact Z δ, y.a = a ∧ y.b = b ∧ -y.s = x) :
    ContinuousOn (arcMean a b Q) I := by
  let e := torusOperatorMode 1 (0 : Grid 4)
  have hc : ContinuousOn (fun x => ∫ z, arcEntry a b x z ∂(Q : Measure Z)) I := by
    apply continuousOn_of_dominated (bound := fun _ => ‖e‖*((C+C*(t/δ)*C)*‖e‖))
    · intro x hx
      obtain ⟨y,rfl,rfl,rfl⟩ := hy x hx
      exact y.arc_meas.aestronglyMeasurable
    · intro x hx
      obtain ⟨y,rfl,rfl,rfl⟩ := hy x hx
      exact .of_forall fun z => y.arc_bound hb (ht _ hx) z (hu z)
    · exact integrable_const _
    · refine .of_forall fun z x hx => ?_
      obtain ⟨y,rfl,rfl,rfl⟩ := hy x hx
      let l := (innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 e)
      exact (l.continuous.continuousAt.comp (y.arc_reg z)).continuousWithinAt
  have hr : Continuous (fun x => (radiusTime x:ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun x =>
      (radius_deriv x).continuousAt)
  exact Complex.continuous_re.comp_continuousOn (hr.continuousOn.mul hc)

end Critical.Trajectory.FirstContact
