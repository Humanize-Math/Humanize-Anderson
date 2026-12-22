import Critical.TangentFlowJumpSparse
import Critical.TangentFlowJumpPatch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalJumpLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalJumpLocalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open scoped ContinuousMap
open Outer.Block Outer.Start Metric
local notation "ν₁" => Seed.product P

namespace Room

variable (h : s.Room w)
local notation "r" => Real.sqrt (s.grid.t (j+1))

def cellSpeed (j : ℕ) (v : Input) (z : ℕ → Ω) :=
  h.maskRate j z v (h.jet v s.surface j z)

def localSpeed (j : ℕ) (v : Input) (E : Set (ℕ → Ω)) (C : ℝ) : Prop :=
  ∀ x : UnitTorus, ∃ d : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ d z) ∧ Major (ν₁) E 2 d C ∧
    ∀ z, ∀ y ∈ testing (2*Real.sqrt (s.grid.t (j+1))) x, |h.cellSpeed j v z y| ≤ d z

theorem mark_speed (hj : j < s.grid.k) (ha : h.Activation (j+1) τ)
    (hp : 0 ≤ τ) (hr : 0 ≤ ρ) (hr' : 9^4*τ ≤ ρ^2)
    (hs : h.localSpeed j v E C) :
    LocalMark (ν₁) E (r) ρ (Shot.priceAt s j*C)
      (fun z => s.update j (h.cellSpeed j v z)) := by
  refine ⟨?_,fun x => ?_⟩
  · obtain ⟨_,_,hd,_⟩ := hs 0
    exact mul_nonneg (div_nonneg q.setup.nonneg (s.grid.pos _).le) hd.1
  obtain ⟨d,hd,hm,hq⟩ := hs x
  let Q : (ℕ → Ω) → C(UnitTorus,ℝ) := fun z =>
    ⟨fun y => max (-d z) (min (d z) (h.cellSpeed j v z y)),
      continuous_const.max (continuous_const.min (h.cellSpeed j v z).continuous)⟩
  have he (z y) (hy : h.mask j z y = 0) : Q z y = 0 := by
    change max _ (min _ (h.maskRate j z v _ y)) = 0
    rw [h.inactive_rate j z v _ y hy,min_eq_right (hd z),max_eq_right (neg_nonpos.mpr (hd z))]
  have hh : Major (ν₁) E 2 (fun z => ‖Q z‖) C := by
    refine hm.mono le_rfl (.of_forall fun z => (ContinuousMap.norm_le _ (hd z)).mpr fun y => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [hd z]) (min_le_left _ _)⟩
  refine ⟨_,h.mark_jump hj ha hp hr hr' Q he hh,?_⟩
  intro z f hf
  have ht : s.update j (h.cellSpeed j v z-Q z) f = 0 := by
    refine (insert_support s j _ hf).2 ?_
    intro y hy
    rw [two_mul] at hq
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hq z y hy)
    change h.cellSpeed j v z y - max _ (min _ (h.cellSpeed j v z y)) = 0
    rw [min_eq_right h₂,max_eq_right h₁,sub_self]
  rwa [map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at ht
end Room
end Gauge
end Critical.Shield.Method.Vary
