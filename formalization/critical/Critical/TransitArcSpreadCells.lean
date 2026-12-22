import Critical.TransitArcSpreadField
import Critical.AlarmMassSchur

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadCellsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

open Seed Shield.Alarm
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {b : Seed.Cover w} {F G₁ : Ω → E₀}

def splitInner (b : Seed.Cover w) (c : ℝ) (F G : Ω → E₀) (i : Fin b.n) (z : Ω) :=
  c*(⟪slice b i (F z),G z⟫_ℂ).re/w^2

omit [MeasurableSpace Ω] in
theorem splitInner_sum (b : Seed.Cover w) (hw : 0 < w) (c : ℝ)
    (F G : Ω → E₀) (z : Ω) :
    c*(⟪F z,G z⟫_ℂ).re = w^2 * ∑ i, splitInner b c F G i z := by
  unfold splitInner
  rw [← Finset.sum_div,← Finset.mul_sum,← Complex.re_sum,← sum_inner,slice_sum,
    mul_div_cancel₀ _ (pow_ne_zero 2 hw.ne')]

def SplitBound (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Seed.Cover w)
    (c : ℝ) (F G : Ω → E₀) (ρ : ℝ) : Prop :=
  ∃ A D κ : ℝ, 0 < D ∧ 0 < κ ∧ A^2*clusterCost D κ ≤ ρ^2 ∧
    Clustered μ b (splitInner b c F G) A D κ

theorem SplitBound.spread (h : SplitBound μ b p F G₁ ρ)
    (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ ρ)
    (he : ∀ z, X z = p*(⟪F z,G₁ z⟫_ℂ).re) : SpreadAt μ X ρ := by
  obtain ⟨A,D,κ,hd,hk,hc,h⟩ := h
  exact h.total hw hu hd hk hr hc fun z => (he z).trans (splitInner_sum b hw p F G₁ z)

theorem low_vector (e : E₀) (he : ‖e‖ = 1) (p : ℝ) (R : Op) :
    diagonal e p R = p*(⟪e,displacement e p R⟫_ℂ).re := by
  rw [diagonal,entry,displacement,inner_sub_right,inner_smul_right,Complex.sub_re,
    Complex.re_ofReal_mul,inner_self_eq_norm_sq_to_K,he]
  norm_num
  ring

end Critical.LinearFlow.Meter
