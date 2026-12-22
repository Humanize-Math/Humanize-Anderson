import Critical.OriginVelocityTail
import Critical.OriginVelocityMoves

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovSquared : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem jet_second (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    Paid (ν₁) (fun z => tailField ψ (Seed.copy W 0) h.data.i h.data.g D z ^ 2) (Real.exp (-900*A)) := by
  obtain ⟨D,hD,ht⟩ := tail_second ψ (Seed.copy W 0)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop (16416:ℝ),eventually_ge_atTop D,
    eventually_ge_atTop (2*(ψ.radius+3))] with N hn hd hk
  intro A θ s w h hw p
  have hl := p.low.trans hw.1
  have he : N ≤ h.data.i.length := hl.trans (record_length h.pos w.2.1).ge
  have hu := he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hi := Charge.point_clear ψ (hk.trans hl) h.data
  have hr := ht (p.positive.le.trans he) (hn.trans hu) hi h.data.g_positive
    (h.plate_strength hw p).2.2
  refine hr.raise ?_
  rw [← mul_one_div,Seed.inv_sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hd.trans hu) (Real.exp_pos _).le) 2) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have ha : A ≤ h.data.i.length := hw.1.trans (record_length h.pos w.2.1).ge
  linarith only [ha,s.pos]


open RollingNoise.Six

theorem velocity_charge (d : JetSplit φ) (hi : Real.exp (-(A+2)) < h.data.i.ε)
    {D F : ℝ} (hd : 0 < D) (hf : 0 < F) :
    ∀ᵐ z ∂ν₀, h.weightAt lengthMove z ^ 2 ≤
      4*((d.a*D+d.b*F)/h.data.i.ε^2)^2 +
      (4*d.a^2*(tailField d.up (Seed.copy W 0) h.data.i h.data.g D z)^2 +
      4*d.b^2*(tailField d.down (Seed.copy W 0) h.data.i h.data.g F z)^2) := by
  filter_upwards [h.derivative_eq d hi] with z hz
  have he : h.weightAt lengthMove z = ‖h.roughJet lengthMove z‖ := by
    rw [weightAt,h.length_initial]
    change max (‖(0:Lifts.MatrixData)‖*s.reserve) _ = _
    rw [norm_zero,zero_mul,max_eq_right (norm_nonneg _)]
  rw [he,hz,norm_neg]
  have hu (ψ : UnitTorusMollifier) (c : ℝ) (hc : 0 < c) {U : ℝ} (hU : 0 < U) :
      ‖(c:ℂ) • h.fresh ψ z‖ ≤ c*(U/h.data.i.ε^2 +
        |tailField ψ (Seed.copy W 0) h.data.i h.data.g U z|) := by
    refine (norm_smul_le (c:ℂ) (h.fresh ψ z)).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left ((h.fresh_bound ψ z).trans
      (tail_norm ψ _ hU.le z)) hc.le
  let U := (d.a*D+d.b*F)/h.data.i.ε^2
  let X := tailField d.up (Seed.copy W 0) h.data.i h.data.g D z
  let Y := tailField d.down (Seed.copy W 0) h.data.i h.data.g F z
  have hh := (norm_sub_le _ _).trans (add_le_add (hu d.up _ d.positive hd)
    (hu d.down _ d.positive' hf))
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  have h₀ (a b c : ℝ) : (a+b+c)^2 ≤ 4*a^2+(4*b^2+4*c^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),sq_nonneg a,
      sq_nonneg b,sq_nonneg c]
  refine le_trans (le_of_eq ?_) ((h₀ U (d.a*|X|) (d.b*|Y|)).trans_eq ?_)
  · unfold U X Y
    ring
  · rw [mul_pow,mul_pow, sq_abs,sq_abs]
    unfold U X Y
    ring

end Room
end Gauge
end Critical.Shield.Method.Vary

