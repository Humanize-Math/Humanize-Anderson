import Critical.TangentThirdSafety

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thirdGuardedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open RealAxis.HeatSymbol Outer Outer.Residual TwoLoop.Return Charge

open Paths Shot Outer.Residual.Touch

open Outer.Start Outer.Residual.ThirdLocal
open Shield.Alarm.OffBall.Collar


theorem guard_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    w ∈ Plate β J A → ∀ p : Fit N A θ,
    let r := s.scheduled p hu (Nat.zero_le _)
    Guard (h.contact r.bound r.arc) A := by
  let D := q.setup.potential*startFactor B
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((allowance_poly q.beta (fixedPrice q B) 1).and
    ((allowance_poly q.beta (|D|+D^2/β) 2).and (small_sections q.setup.beta)))
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (256:ℝ),
    grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B))] with N hn hl hx hx' hj hf
  intro A θ s w h hw p r
  let σ := Tangent.Radii.radius N A θ 0
  let a := h.contact r.bound r.arc
  have ha := hl.trans p.low
  have hp := s.pos
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have heq : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  obtain ⟨ht,hg,hh⟩ := hU _ (hn.trans p.low)
  rw [pow_one] at ht
  have hv : allowance β A ≤ Real.exp A := Real.exp_le_exp.mpr
    (mul_le_of_le_one_left hp.le (by linarith only [hu] : β/1000 ≤ 1))
  have hr : Real.exp (-3*A) ≤ a.S := by
    refine le_trans ?_ (h.plate_physical hw p hx hx' hj hf heq).1
    rw [show h.data.i.ε = _ from record_scale h.pos w.2.1,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [ha,(Plate.limits hw hp.le).2]
  have hup : a.S ≤ 1 := by
    have hu' : Real.sqrt a.S ≤ 1 := (hh _ (s.grid.onArc r.bound r.arc).short).1
    simpa only [Real.sq_sqrt a.positive.le,one_pow] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hu' 2
  refine ⟨ha,hr,hup,?_,fun z i => (h.slot_state i p r.bound r.arc heq z).trans (ht.trans hv)⟩
  intro z i
  let d := q.setup.potential/s.startTime
  have hd : 0 ≤ d := div_nonneg q.setup.bound s.startTime_pos.le
  have h₀ : a.S*d ≤ D*A := by
    unfold d D
    rw [show a.S*(q.setup.potential/s.startTime) = q.setup.potential*(a.S/s.startTime) by ring,
      mul_assoc,heq]
    exact mul_le_mul_of_nonneg_left (radius_ratio s p) q.setup.bound
  have h₁ := mul_nonneg a.positive.le hd
  have h₂ : a.S*(d+d*(a.S/β)*d) ≤ Real.exp A := by
    rw [show a.S*(d+d*(a.S/β)*d) = a.S*d + (a.S*d)^2/β by ring]
    refine (add_le_add h₀ (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ h₁ h₀ 2) q.beta.le)).trans (le_trans ?_ (hg.trans hv))
    have h₃ : D*A ≤ |D| * A^2 := mul_le_mul (le_abs_self _) (by nlinarith only [ha]) hp.le
      (abs_nonneg _)
    exact le_trans (add_le_add h₃ le_rfl) (le_of_eq (by ring))
  have h₄ : d+d*(a.S/β)*d ≤ Real.exp (4*A) := by
    apply le_of_mul_le_mul_left _ a.positive
    refine h₂.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le))
    rw [← Real.exp_add];congr 1;ring
  refine (a.field_bound hd (fun z => h.bounded r.bound (restore W z)) (e i) z).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
  exact h₄

end Room
end Gauge
end Critical.Shield.Method.Vary
