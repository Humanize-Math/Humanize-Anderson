import Critical.TangentFlowSpacePairTail
import Critical.TangentFlowJumpEstimate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpacePairPatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpacePairPatchTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open Outer.Block Outer.Start Metric Tangent.Even
local notation "ν₁" => Seed.product P

namespace Room

variable (h : s.Room w)

theorem corrected_patch (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (ht : (h.contact hj hy).S = σ^2) (hu : σ^2 ≤ 1)
    (hs : 0 < σ) {k : I} (hE : MeasurableSet E)
    {V : (ℕ → Ω) → Op}
    (hb : ∀ x, Capped ((ν₀).restrict E) 8 (fun z =>
      ballNorm x (2*σ) (Shot.sandwich (h.contact hj hy) z v.2.1 (V z) (e k))) L) :
    PatchBound (ν₁) E σ (jumpWeight (σ^2) 3 k * L)
      (fun z => Cubic.pushed (Readout.reference h.data) (h.fixedField j) y v.2.1 (V z) z k) := by
  let a := h.contact hj hy
  let c := ((a.base^2/Shot.shortAt a k:ℝ):ℂ)
  refine PatchBound.scaled (c:=c) hE hs hb ?_ ?_
  · filter_upwards with z
    have hu := Shot.pushed_plane a z k v.2.1 (V z)
    change Cubic.pushed _ _ (- -y) _ _ _ _ = _ at hu
    rwa [neg_neg] at hu
  · have hs' := Shot.short_pos a k
    have hp := a.base_pos
    have hh : a.S ≤ 1 := ht.trans_le hu
    have he : a.S / Shot.shortAt a k ≤ jumpWeight (σ^2) 3 k := by
      refine (Shot.price_diagonal a k hh).trans ?_
      rw [← ht]
      change _ ≤ 3*(1+a.S*frequency k)
      have hf : 0 ≤ frequency k := squareSum_nonneg _
      linarith only [mul_nonneg a.positive.le hf]
    have hb' : a.base ≤ a.S := cutoffGreenSymbol_le_time zero_lt_one
    rw [show ‖c‖ = a.base^2 / Shot.shortAt a k by
      unfold c;rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hb' 2) hs'.le).trans ?_
    exact le_trans (le_of_eq (by rw [← ht]; ring))
      (mul_le_mul_of_nonneg_right he (sq_nonneg _))

end Room
end Gauge
end Critical.Shield.Method.Vary
