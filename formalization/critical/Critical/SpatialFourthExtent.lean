import Critical.SpatialFourthBlock

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthExtentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

variable {ρ : ℝ} {Q P' : C(UnitTorus,ℝ)}

def wideFactor (_s : Gauge W φ m B A) := (4*(m.C*(⌊A⌋₊:ℝ)+3))^2

theorem wide_nonneg (s : Gauge W φ m B A) : 0 ≤ wideFactor s := sq_nonneg _

theorem block_nonneg (s : Gauge W φ m B A) (C : ℝ) : 0 ≤ blockFactor s C := by
  have h₀ := q.setup.nonneg
  have h₁ := responseGain_nonneg m
  unfold blockFactor
  positivity

theorem Crowded.support (hh : Crowded s j i Q ρ) (hs : ∀ x, Q x = 0 → P' x = 0) :
    Crowded s j i P' ρ := by
  intro x
  refine le_trans ?_ (hh x)
  exact Real.sqrt_le_sqrt (measureReal_mono (fun y hy => ⟨hy.1,fun hz => hy.2 (hs y hz)⟩))

theorem wide_occupancy (hj : j < s.grid.k) (hi : i < j) (Q : C(UnitTorus,ℝ)) :
    Crowded s j i Q (wideFactor s) := by
  intro x
  have hm := m.size
  have hd := Real.sqrt_pos.mpr (s.grid.pos (i+1))
  have ht := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hv := spread_squared hj hi
  let r := (range₀)+(r₁)+2*(r₀)
  have hr : 0 < r := by unfold r; positivity
  have hh : Spatial.Gate.occupied x (range₀) (r₀) Q ⊆ Metric.ball x (2*r) := by
    intro y hy
    change dist y x < 2*r
    have hh : dist y x ≤ (range₀)+2*(r₀) := hy.1
    unfold r
    linarith only [hh,ht,hd,show 0 ≤ (range₀) by positivity]
  refine (Real.sqrt_le_sqrt ((measureReal_mono hh).trans (Seed.ball_upper x (by positivity)))).trans ?_
  rw [show (2*(2*r))^4 = ((4*r)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),mul_comm τ]
  exact hv

end Room
end Gauge
end Critical.Shield.Method.Vary
