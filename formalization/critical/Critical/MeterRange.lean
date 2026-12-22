import Critical.MeterJetMeas

/-! No separability assumption on all bounded operators is needed:
both inverse and differentiated matrix factor are continuous in
the potential on its actual range. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

namespace Shot
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)


private theorem via_range (V F : Z → UnitTorusOperator) (hv : StronglyMeasurable V)
    (h : ∀ z, ∃ C : ℝ, ∀ y, ‖F z-F y‖ ≤ C*‖V z-V y‖) : StronglyMeasurable F := by
  letI : MeasurableSpace UnitTorusOperator := borel _
  letI : BorelSpace UnitTorusOperator := ⟨rfl⟩
  let U := Set.range V
  haveI : SecondCountableTopology U := hv.isSeparable_range.secondCountableTopology
  let g : Z → U := fun z => ⟨V z,mem_range_self z⟩
  let f (x : U) : Z := x.property.choose
  have hh (x : U) : V (f x) = x.val := x.property.choose_spec
  have he : Continuous (F ∘ f) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨C,hC⟩ := h (f x)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hl := (((show Continuous (fun x : U => x.val) from continuous_subtype_val).tendsto x).sub
      (tendsto_const_nhds (x := x.val))).norm.const_mul C
    rw [sub_self,norm_zero,mul_zero] at hl
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hl
    rw [norm_sub_rev]
    have hi := hC (f y)
    rw [hh,hh,norm_sub_rev x.val] at hi
    exact hi
  have hi : F = (F ∘ f) ∘ g := by
    funext z
    obtain ⟨_,hc⟩ := h z
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    have hh' := hc (f (g z))
    rw [hh,show (g z).val = V z from rfl,sub_self,norm_zero,mul_zero] at hh'
    exact hh'
  rw [hi]
  exact he.comp_stronglyMeasurable (show Measurable g from hv.measurable.subtype_mk).stronglyMeasurable

private theorem resolvent_difference (y : Z) (f : UnitTorusL2) :
    lift a z f - lift a y f = lift a z ((a.b.V y - a.b.V z) (a.G y f)) := by
  apply Subtype.ext
  rw [Submodule.coe_sub,lift_eq,lift_eq,lift_eq]
  have he : a.T z (lift a y f) = f - (a.b.V y - a.b.V z) (a.G y f) := by
    have hl : a.T y (lift a y f) = f := (a.inverse y).apply_inverse _
    rw [Contact.T,RealAxis.HeatSymbol.screened_apply,Sample.apply,lift_eq] at hl
    rw [Contact.T,RealAxis.HeatSymbol.screened_apply,Sample.apply,lift_eq,
      ContinuousLinearMap.sub_apply]
    apply eq_sub_of_add_eq
    refine Eq.trans ?_ hl
    abel
  have hu := (a.inverse z).inverse_apply (lift a y f)
  rw [he,map_sub,lift_eq] at hu
  exact (sub_eq_iff_eq_add).mpr ((sub_eq_iff_eq_add.mp hu).trans (add_comm _ _))

private theorem factor (J : Z → UnitTorusOperator) (hv : StronglyMeasurable a.b.V)
    (he : ∀ z y, J z - J y = J z * ((a.b.V y-a.b.V z) * a.G y)) :
    StronglyMeasurable J := by
  refine via_range a.b.V J hv fun z => ⟨‖J z‖ * (a.S/δ),fun y => ?_⟩
  rw [he,norm_sub_rev (a.b.V z)]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (a.solve y).choose_spec.2 (norm_nonneg _)))
    (norm_nonneg _)).trans_eq ?_)
  ring

theorem green_meas (hv : StronglyMeasurable a.b.V) : StronglyMeasurable a.G := by
  refine factor a _ hv fun z y => ?_
  ext f : 1
  exact congrArg Subtype.val (resolvent_difference a z y f)

theorem insertion_meas (hv : StronglyMeasurable a.b.V) (v : State) :
    StronglyMeasurable (fun z => insertion a z v) := by
  refine factor a _ hv fun z y => ?_
  ext f : 1
  have hh := congrArg (kineticJet v) (resolvent_difference a z y f)
  rw [map_sub] at hh
  exact hh

end Shot
end Gauge
end Critical.Shield.Method.Vary
