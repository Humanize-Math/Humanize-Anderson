import Critical.ResidualValue
import Critical.WardBound
import Critical.AlarmColumnMix

/-! Second moments of complex probes and their centered covariances. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsRMSFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsRMSTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}


theorem RMS.pos (h : RMS P X A) : 0 ≤ A := h.energy.pos

theorem RMS.int (h : RMS P X A) : Integrable X μ :=
  ((memLp_two_iff_integrable_sq_norm h.meas.aestronglyMeasurable).mpr h.energy.int).integrable
    one_le_two

theorem RMS.weaken (h : RMS P X A) (ha : A ≤ B) : RMS P X B :=
  ⟨h.meas,h.pos.trans ha,h.energy.nn,h.energy.meas,h.energy.int,
    h.energy.bound.trans (pow_le_pow_left₀ h.pos ha 2)⟩

theorem RMS.of_bound (hm : Measurable X) (ha : 0 ≤ A) (hb : ∀ z, ‖X z‖ ≤ A) :
    RMS P X A := by
  have hh : Modulation.Energy P (fun _ => A) A :=
    ⟨ha,fun _ => ha,measurable_const,integrable_const _,by simp⟩
  exact second_of hh hm (t := 1) (fun z => by rw [one_mul];exact hb z)
    zero_lt_one (by rw [one_mul])

theorem RMS.combine (h : RMS P X A) (k : RMS P Y B)
    (hm : Measurable F) (hb : ∀ z, ‖F z‖ ≤ ‖X z‖+‖Y z‖) : RMS P F (A+B) :=
  second_of (h.energy.add k.energy) hm (t := 1) (fun z => by rw [one_mul]; exact hb z)
    zero_lt_one (by rw [one_mul])

theorem RMS.add (h : RMS P X A) (k : RMS P Y B) :
    RMS P (fun z => X z+Y z) (A+B) := h.combine k (h.meas.add k.meas) (fun _ => norm_add_le _ _)

theorem RMS.sub (h : RMS P X A) (k : RMS P Y B) :
    RMS P (fun z => X z-Y z) (A+B) := h.combine k (h.meas.sub k.meas) (fun _ => norm_sub_le _ _)

theorem RMS.average (h : RMS P X A) : ‖∫ z, X z ∂μ‖ ≤ A := by
  have hc : Modulation.Energy P (fun _ => 1) 1 :=
    ⟨zero_le_one,fun _ => zero_le_one,measurable_const,integrable_const _,by simp⟩
  exact (norm_integral_le_integral_norm _).trans (by simpa only [one_mul] using
    (hc.cross h.energy).2)

theorem RMS.center (h : RMS P X A) : RMS P (centeredRead P X) (2*A) := by
  rw [two_mul]
  exact h.sub (RMS.of_bound measurable_const h.pos (fun _ => h.average))

theorem RMS.pair (h : RMS P X A) (k : RMS P Y B) :
    Integrable (fun z => X z * conj (Y z)) μ ∧
    ‖∫ z, X z * conj (Y z) ∂μ‖ ≤ A*B := by
  obtain ⟨hi,hb⟩ := h.energy.cross k.energy
  have hm := h.meas.mul (continuous_star.measurable.comp k.meas)
  have he (z) : ‖X z*conj (Y z)‖ ≤ ‖X z‖*‖Y z‖ := by rw [norm_mul,Complex.norm_conj]
  exact ⟨hi.mono' hm.aestronglyMeasurable (.of_forall he),
    (norm_integral_le_of_norm_le hi (.of_forall he)).trans hb⟩

def covar (P : ProbabilityMeasure Ω) (X Y : Ω → ℂ) :=
  ∫ z, centeredRead P X z * conj (centeredRead P Y z) ∂(P : Measure Ω)

theorem RMS.cov (h : RMS P X A) (k : RMS P Y B) :
    ‖covar P X Y‖ ≤ 4*A*B :=
  (h.center.pair k.center).2.trans_eq (by ring)

end Residual

end Critical.Trajectory.FirstContact.Outer
