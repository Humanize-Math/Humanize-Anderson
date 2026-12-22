import Critical.SpatialFourthPower

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance spatialFourthCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

set_option Elab.async false
open Shot Spatial.Gate
variable {U V C F S : ℝ} {k i J : ℕ}

namespace PlaneCost
variable {d : ℝ}

structure Allowance (s : Gauge W φ m B A) (d C K U V S F : ℝ) (k : ℕ) : Prop where
  eight : 8 ≤ d
  scale : Cap d 1 (⌊A⌋₊:ℝ)
  count : Cap d 1 (k:ℝ)
  stencil : Cap d 1 m.C
  gain : Cap d 1 (responseGain m)
  jitter : Cap d 1 jitterRate
  amplitude : Cap d 1 q.setup.M
  slot : Cap d 2 C
  root : Cap d 1 (Real.sqrt C)
  bare : Cap d 1 (U*F*S)
  aux : Cap d 1 (motionFactor m K V U*F*S)
  seed : Cap d 1 (U*F)
  fee : Cap d 1 (motionFactor m K V U*F)

def degree (J : ℕ) := 80*(J+2)

namespace Allowance
variable (p : Allowance s d C K U V S F k)
include p

theorem two : 2 ≤ d := by linarith only [p.eight]

theorem num : Cap d 1 2 := Cap.init (by norm_num) p.two

theorem spread : Cap d 10 (wideFactor s) := by
  have hh : Cap d 1 3 := Cap.init (by norm_num) (by linarith only [p.eight])
  have he : Cap d 1 4 := Cap.init (by norm_num) (by linarith only [p.eight])
  exact (he.mul ((p.stencil.mul p.scale).add hh p.two)).power 2

theorem block : Cap d 17 (blockFactor s C) :=
  ((((p.num.mul p.gain).mul p.amplitude).mul p.spread).mul (p.slot.power 2))

theorem budget : Cap d (29*(J+1)) (FeedbackGain s C k J) :=
  ((Cap.unit d).add (p.count.mul (p.block.mul p.spread)) p.two).power (J+1)

theorem load : Cap d 21 (initialPrice s C U S F) := by
  have hh := Cap.init (by norm_num) p.eight
  have hp := ((p.num.mul p.gain).mul p.spread).mul p.root
  have ht := ((p.num.mul p.gain).mul hh).mul p.bare
  unfold initialPrice
  rw [show 2*responseGain m*(8*U*F)*S = 2*responseGain m*8*(U*F*S) by ring]
  exact ((hp.mul hh).add ht p.two).add p.jitter p.two

theorem mark : Cap d 4 (markPrice m K U V S F) := by
  have ht := ((p.num.mul p.gain).mul p.amplitude).mul p.aux
  unfold markPrice
  rw [show 2*responseGain m*(q.setup.M*motionFactor m K V U*F)*S =
    2*responseGain m*q.setup.M*(motionFactor m K V U*F*S) by ring]
  exact ht

theorem stability (J : ℕ) :
    2*FeedbackGain s C k J*k*blockFactor s C ≤ d^degree J := by
  have he := ((p.num.mul (p.budget (J:=J))).mul p.count).mul p.block
  exact (he.extend p.two (show _ ≤ degree J by unfold degree; omega)).le

theorem sensor (J : ℕ) :
    terminalPrice s C K U V S F k J ≤ d^degree J := by
  have hh := Cap.init (by norm_num) p.eight
  have hp := (p.root.mul hh).add (hh.mul p.seed) p.two
  have hr := ((p.num.mul (p.budget (J:=J))).mul (p.load.add (p.count.mul p.mark) p.two))
  have hs := ((p.amplitude.mul (p.slot.power 2)).mul p.spread).mul hr
  have ht := hp.add (p.count.mul (hs.add (p.amplitude.mul p.fee) p.two)) p.two
  unfold terminalPrice
  rw [mul_assoc (8:ℝ) U F,mul_assoc q.setup.M (motionFactor m K V U) F]
  exact (ht.extend p.two (show _ ≤ degree J by unfold degree; omega)).le

end Allowance
end PlaneCost

end Room
end Gauge
end Critical.Shield.Method.Vary
