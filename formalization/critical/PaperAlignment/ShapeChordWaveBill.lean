import PaperAlignment.ShapeChordWaveTail
import PaperAlignment.ShapeChordRegion

/-! Uniform integrated price of the differentiated wave on the good
set, with the full Gaussian contraction subtracted. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance chordWaveBillOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Shot Outer

open TwoLoop.Return.FinitePart
theorem signed_bill (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    ∀ j < s.grid.k, let σ := Tangent.Radii.radius N A θ 0
    s.grid.t j ≤ σ^2 → σ ≤ 1 → h.Activation j (Real.exp (-β*A)) →
    Paid (ν₁) (h.jetBill ψ σ j) (2*allowance β A*Real.exp (-(β/2)*A)) := by
  obtain ⟨D,hD,ht⟩ := all_jet_tail W ψ m B J
  obtain ⟨L,hL⟩ := eventually_atTop.1 (allowance_poly q.beta (D*(Real.exp 1)^2) 2)
  filter_upwards [ht,all_bill_ceiling W m B,all_bill_exp W m B q.beta,
    eventually_ge_atTop L,grows.eventually (eventually_ge_atTop (1:ℝ))] with N hf hs ha hn hx
  intro φ A θ s w h hw p j hj σ ht hσ hβ
  have hc := h.jetBill_price ψ σ j hσ (p.pos (Nat.zero_le _)) hD
    (hs h p j hj ht) (ha h p j hj ht hβ) (hf h hw p)
  have he : root N ≤ A := (le_self_pow₀ hx (by decide : (100:ℕ) ≠ 0)).trans
    ((hundred (zero_lt_one.trans p.positive)).le.trans p.low)
  have hp := q.beta
  have hl := hL A (hn.trans p.low)
  have hr : D*(σ^2/h.data.i.ε^2) ≤ allowance β A := by
    refine (mul_le_mul_of_nonneg_left (h.shot_ratio hw p) hD.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hx) he 2)
      (by positivity)).trans hl
  have hl' : 1 ≤ allowance β A := Real.one_le_exp_iff.mpr (by have := s.pos; positivity)
  have he' : Real.exp (-3*A) ≤ Real.exp (-(β/2)*A) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith only [hu]) s.pos.le
  refine hc.raise ?_
  have hd := mul_le_mul_of_nonneg_right hr (Real.exp_pos (-(β/2)*A)).le
  have hi := mul_le_mul_of_nonneg_right hl' (Real.exp_pos (-(β/2)*A)).le
  linarith only [he',hd,hi]

end Room
end Gauge
end Critical.Shield.Method.Vary
end