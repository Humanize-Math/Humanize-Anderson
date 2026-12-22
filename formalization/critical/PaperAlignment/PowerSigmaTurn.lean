import PaperAlignment.PowerSigmaTurnFace
import Critical.SpatialRestartOrbitTerminalTail

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanTurnEndInstRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option pp.deepTerms false
set_option Elab.async false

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
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}


open Scan
open private turn_cold_data from Critical.SpatialRestartOrbitTerminalTail

theorem turn_ratio (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ J in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ A in atTop, TurnRatio W φ m B J R C A := by
  obtain ⟨K,hK,hm,hk⟩ := fourfold_capacity q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 4*β := hδ.trans (le_mul_of_one_le_left q.beta.le (by norm_num))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,h⟩ := (turn_cold_data W φ m hB d hT).exists
  filter_upwards [large_height φ (rateAt l) q.beta (6*R)] with J hJ
  obtain ⟨e,hz,hp,hmean⟩ := h J
  obtain ⟨C,hC,hc⟩ := prefix_ratio hp hz d.moving d.profiles
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,trusted (by norm_num) hB d hh hK hk' hT hp (hmean K hm)] with A hc ht
  intro s x hu j y hx hv hj hy hlo hhi l' hl' p
  exact turn_ratio_face (A:=A) (s:=s) (J:=J) (R:=R) (C:=C) (-A,x,0) hu hj hy hx hv (rates:=rateAt l)
    (by linarith only [hR,hJ]) ht hlo hhi l' hl' p (neg_neg A) (hc hu)
end Room
end Gauge
end Critical.Shield.Method.Vary
end

