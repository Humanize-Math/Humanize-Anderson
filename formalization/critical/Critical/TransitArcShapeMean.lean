import Critical.TransitArcShapeEnergy
import Critical.TransitArcReplayRapid

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShapeMeanSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual

theorem shape_average {F : I → Ω → ℝ} (hf : ∀ k, Integrable (F k) μ)
    (hh : ∀ z, |cosine (fun k => F k z) i j| ≤ B) :
    |cosine (mean μ F) i j| ≤ B := by
  let k := direction i j
  have he : cosine (mean μ F) i j = ∫ z, cosine (fun l => F l z) i j ∂μ := by
    change ((∫ z, F 0 z ∂μ) - ((∫ z, F k z ∂μ)+(∫ z, F (-k) z ∂μ))/2)/unit =
      ∫ z, (F 0 z - (F k z+F (-k) z)/2)/unit ∂μ
    have hq : Integrable (fun z => (F k z + F (-k) z)/2) μ :=
      ((hf k).add (hf (-k))).div_const 2
    rw [integral_div,integral_sub (hf 0) hq,integral_div,integral_add (hf k) (hf (-k))]
  rw [he,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C:=B) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hh z)).trans_eq (by simp)

theorem Safe.shape_mean (h : Safe d t a M) (hu : t ≤ 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ C) (hk : 0 < κ)
    (hh : ∀ z, Rapid (reaction d t (line a s) z) (Real.sqrt t) C κ) (i j : Fin 4) :
    |cosine (mean μ (energy d t a s)) i j| ≤ ‖a‖*shapePrice (C*Real.exp (8*κ)*shellFactor κ) := by
  have ht := h.origin.positive
  have ha := h.origin.small
  have hw := Real.sqrt_pos.mpr ht
  have he := direction_bound i j
  refine shape_average (fun k => (h.energyMom k).int hs) ?_
  intro z
  have hr := rapid_modulation _ (fun {_ _} hf => hh z hf) hc hw (Real.sqrt_le_one.mpr hu) hk he
  rw [Real.sq_sqrt ht.le] at hr
  have hv : 0 ≤ C*Real.exp (8*κ)*shellFactor κ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hr.zero) ht
  exact shape_energy hr ((h _ hs).symmetric z) ht hu (line_norm ha hs) hv
    (connector_smooth ht ha hs he)

end Critical.LinearFlow.Meter
