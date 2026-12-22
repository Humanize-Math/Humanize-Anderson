import Critical.TransitArcMeanCosine
import Critical.TransitArcLegTransfer
import Critical.FastWaveMove
import Critical.FastColumnAnchor

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcMeanReadSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample (ℕ → Ω)}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

local instance arcMeanReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem mean_split {p u a b : ℝ} (hu : 0 < u) (ha : 0 < a) (he : a-p = b)
    (r : ℝ) :
    p^2*r-p+b = p^2/u*(u*(r-a⁻¹))+b^2/a := by
  subst b
  field_simp
  ring

theorem Secure.residual_split (h : Secure d t a M) (g : Frame d x)
    (hx : ‖x‖ ≤ 1/8) (k : I) (z : ℕ → Ω) :
    residual d t x a k z =
      (refSum t a k)^2/refSum t a 0 *
        entry (mode k) (switchedColumn d h.positive hx h.small z) +
        (metricSymbol (x-a) k)^2/switchedMass t x a k := by
  have he : switchedMass t x a k - refSum t a k = metricSymbol (x-a) k := by
    rw [switchedMass,refSum,add_sub_add_right_eq_sub,symbol_sub]
  have se : entry (mode k) (switchedColumn d h.positive hx h.small z) =
      refSum t a 0*(entry (mode k) (reaction d t a z)-(switchedMass t x a k)⁻¹) := by
    rw [switchedColumn,entry,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      switchedGreen_mode,inner_smul_right,inner_sub_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one]
    simp only [one_pow,RCLike.ofReal_one,mul_one,Complex.re_ofReal_mul,Complex.sub_re,
      Complex.ofReal_re,entry]
  rw [h.read_residual g,ordinary,diagonal,se]
  exact mean_split (refSum_pos h.positive h.small _) ((by norm_num : (0:ℝ)<1/2).trans_le
    (switchedMass_half h.positive hx h.small k)) he _

theorem Switched.mean_metric (h : Switched i j k) (u : Coordinates.Kinetic) :
    |metricSymbol u k| ≤ 512*‖u‖ := by
  have h₀ : |metricSymbol u (direction i j)| ≤ 512*‖u‖ := by
    simpa only [neg_neg,norm_neg] using direction_cost (-u) i j
  rcases h with rfl|rfl
  · exact h₀
  rwa [symbol_even]

end Critical.LinearFlow.Meter
