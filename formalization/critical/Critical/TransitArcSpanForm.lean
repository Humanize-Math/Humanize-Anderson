import Critical.TransitArcSpanMatch
import Critical.TangentFlowPulseKernel


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spanFormInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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

local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

private theorem span_form {Z : Type} [MeasurableSpace Z] (p : Modes.Sample Z)
    {r R ε : ℝ} {x : UnitTorus} {z z' : Z}
    (hu : ∀ f : UnitTorusL2, Inside f x R → r^2*‖p.V z f-p.V z' f‖ ≤ ε*‖f‖) :
    FormError (p.A z) (p.A z') (r^2) ε (testing R x) := by
  intro u h
  rw [Screen.form,Screen.form,← Complex.sub_re,← inner_sub_left,p.apply,p.apply,
    add_sub_add_left_eq_sub,Screen.mass]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)) (sq_nonneg _)).trans ?_
  rw [← mul_assoc, sq ‖(u:UnitTorusL2)‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu u h) (norm_nonneg _)

open Even.Pieces
variable [StandardBorelSpace Ω]

theorem span_forms (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B : ℝ) :
    ∃ D C c : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.data.i.ε^2 ≤ time (-y) →
    ∀ (x₀ : UnitTorus) {R : ℝ}, D*Real.sqrt (time (-y)) ≤ R →
    ∀ᵐ v ∂Twin.law ν₀ (OffBall.rawInfo W (Metric.closedBall x₀ (R/4))).le,
      ∀ x, dist x x₀ ≤ R/32 →
      let a := h.contact hj.le hy
      let r := Real.sqrt (time (-y))
      FormError (a.b.A v.1) (a.b.A v.2) (r^2)
        (C*Real.exp (-(c*(R/2/16/r)))) (testing (R/2/16/4) x) := by
  obtain ⟨D,H,c,hD,hH,hc,h₁⟩ := flexible_actions hprof
  refine ⟨32*D + 8*(max φ.radius 2),H,c,by linarith [le_max_right φ.radius 2],hH,hc,?_⟩
  filter_upwards [h₁,fits q.setup (2*Real.pi)] with A hN hf
  intro s w h j hj y hy hε x₀ R hR
  let r := Real.sqrt (time (-y))
  let u := s.grid.onArc hj.le hy
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : time (-y) = r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  have ht₀ : s.grid.t j ≤ r^2 := u.before.trans_eq he
  have ht₁ : r^2 ≤ 2*s.grid.t (j+1) := he.symm.trans_le (u.after.trans (mul_le_mul
    (by linarith only [q.setup.small]) (s.grid.step j hj).1 (s.grid.pos _).le (by norm_num)))
  have hfit : Fits q.setup A ⌊A⌋₊ (2*Real.pi) := by
    have hh := hf (record s.pos 0).i (record_length s.pos 0).ge
    rwa [record_length] at hh
  change (32*D + 8*(max φ.radius 2))*r ≤ R at hR
  have hg : 0 < max φ.radius 2 := lt_max_of_lt_right (by norm_num)
  have hd : D*r ≤ R/2/16 := by linarith only [hR,mul_pos hg hw]
  have hl : 8*(max φ.radius 2)*r ≤ R := by linarith only [hR,mul_pos (zero_lt_one.trans_le hD) hw]
  have hp (z : ℕ → Ω) : (h.readTape hj.le hy).b.V (m.restoredTape W φ h.data.i s.grid j z) =
      (h.contact hj.le hy).b.V z := (h.play_current j z).trans (h.potential j z)
  filter_upwards [h.span_matched hj hy hε x₀ hl] with v hm x hx
  have hmatch := hm.shrink (show dist x x₀ + R/2/16 ≤ R/16 by linarith only [hx])
  have h₄ := hN h.data.i s.grid h.data.kinetic h.cube s.rolling_good.2.1.1 s.width
    s.rolling_good hfit rfl h.standard j hj (h.read_clip j) hw ht₀ ht₁ hd hmatch
  apply span_form (h.contact hj.le hy).b
  intro f hf'
  rw [← hp, ← hp]
  exact h₄ f hf'

end Room
end Gauge
end Critical.Shield.Method.Vary
