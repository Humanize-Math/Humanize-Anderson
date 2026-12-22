import Critical.SpatialPath
import Critical.ContactQuarterMultiplier
import Critical.ContactFrozen

/-! Exact dyadic change formulas for the screened equation.
All heat times are positive, including after removal of the two outer
heat factors of the effective potential. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass
variable {t δ : ℝ} (a : HeatSymbol)

theorem heat_add (hs : 0 < s) (ht : 0 < t) (f : UnitTorusL2) :
    heat a (s+t) f = heat a s (heat a t f) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [heat_repr a (add_pos hs ht),heat_repr a hs,heat_repr a ht,← mul_assoc,← Complex.ofReal_mul]
  unfold freeHeatSymbol
  rw [← Real.exp_add]
  congr 3
  ring

theorem heat_green (hs : 0 < s) (ht : 0 < t) (f : UnitTorusL2) :
    heat a s (green a t f) = green a t (heat a s f) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [heat_repr a hs,green_repr a ht,green_repr a ht,heat_repr a hs,mul_left_comm]

variable (y : Contact Z δ) (z : Z)
def peeled := heat y.a (y.S/16) * y.field z * heat y.a (y.S/16)

theorem green_eq : green y.a y.S = y.a.shortGreen y.s := by
  rw [Mass.green,Contact.S,time,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg]

theorem green_L (u : UnitTorusL2) : green y.a y.S (y.a.L y.s u) = heat y.a y.S u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [green_repr _ y.positive,L,torusFourierMultiplier_repr,heat_repr _ y.positive,
    ← mul_assoc,← Complex.ofReal_mul,show time y.s = y.S from rfl,cutoffGreenSymbol_mul_correctionSymbol y.positive (y.a.pos k)]

theorem L_diff (u : UnitTorusL2) :
    y.a.L y.s u = Contact.diff y.a y.S (heat y.a (y.S/2) u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [L,torusFourierMultiplier_repr,Contact.diff_repr _ y.positive,
    heat_repr _ (half_pos y.positive),← mul_assoc,← Complex.ofReal_mul]
  have he : freeHeatSymbol (y.S/2) (y.a.ω k) * freeHeatSymbol (y.S/2) (y.a.ω k) =
      freeHeatSymbol y.S (y.a.ω k) := by
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    ring
  rw [div_mul_eq_mul_div,he,div_eq_iff (cutoffGreenSymbol_pos y.positive (y.a.pos k)).ne'
    |>.mpr ((cutoffGreenSymbol_mul_correctionSymbol y.positive (y.a.pos k)).symm.trans
      (mul_comm _ _))]
  rfl

theorem solve_diff (u : UnitTorusDomain) :
    (u : UnitTorusL2) = y.G z (Contact.diff y.a y.S (heat y.a (y.S/2) u)) +
      y.G z (y.b.A z u) := by
  rw [← L_diff,← map_add,add_comm]
  exact ((y.inverse z).inverse_apply u).symm

theorem solve_field (u : UnitTorusDomain) :
    (u : UnitTorusL2) = heat y.a y.S u +
      green y.a y.S (y.field z (heat y.a y.S u)) + y.G z (y.b.A z u) := by
  have he : y.G z - green y.a y.S = green y.a y.S * y.field z * green y.a y.S := by
    rw [green_eq]
    exact Contact.screened_expansion y.frozen_free (y.inverse z) (y.screened_add z)
  have he' := congrArg (fun T : UnitTorusOperator => T (y.a.L y.s u)) he
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,green_L] at he'
  rw [add_comm (heat _ _ _),← he',sub_add_cancel,← map_add,add_comm]
  exact ((y.inverse z).inverse_apply u).symm

/-- A dyadic increment of the heat regularisation. The intermediate
screen has time `3*t` and the outer heat smoothing is `t`. -/
theorem increment (ht : 0 < t) (hs : y.S = 3*t) (u : UnitTorusDomain) :
    heat y.a t u - heat y.a (4*t) u =
      heat y.a (t-y.S/16) (green y.a y.S
        (peeled y z (heat y.a (y.S-y.S/16) u))) + heat y.a t (y.G z (y.b.A z u)) := by
  have he := congrArg (heat y.a t) (solve_field y z u)
  rw [map_add,map_add,← heat_add _ ht y.positive,show t+y.S = 4*t by linarith] at he
  rw [he,add_sub_right_comm,add_sub_cancel_left,peeled,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← heat_add _ (by have := y.positive; positivity)
      (by linarith only [y.positive]),add_sub_cancel,
    ← heat_green _ (by have := y.positive; positivity) y.positive,
    ← heat_add _ (by linarith only [ht,hs]) (by have := y.positive; positivity),
    sub_add_cancel]

end Critical.Shield.Spatial
