import Critical.TransitFlatConditions

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatCellWeightInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent Tangent.Match
open Lifts (MatrixData)
variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {Γ I : Type} [MeasurableSpace Γ] {h : s.Room w} {U Y : ℝ} {e : State}
local notation "Column" => Tangent.Match.Velocity MatrixData


def massWeight (A : ℝ) := (Real.exp (-A))^2*A^(1/50:ℝ)

theorem massWeight_pos (ha : 0 < A) : 0 < massWeight A := by unfold massWeight; positivity

theorem massWeight_start {θ : ℝ} (p : Tangent.Radii.Fit A A θ) :
    massWeight A ≤ 4*(Tangent.Radii.radius A A θ 0)^2 := by
  have ha := zero_lt_one.trans p.positive
  have hx := (p.brackets (Nat.zero_le _)).1
  rw [p.time_zero,Real.exp_add,show Real.log A/100 = Real.log A*(1/100) by ring,
    ← Real.rpow_def_of_pos ha] at hx
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2)
    (by norm_num : (0:ℝ) ≤ 4))
  rw [massWeight,div_pow,mul_pow,← Real.rpow_mul_natCast ha.le]
  norm_num
  ring

namespace FlatTape
variable {d : FlatTape h Γ I} {b : Bounds}

theorem Estimates.mass_charge (z : d.Estimates b C U e)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U) :
    d.start^2*|e.1| ≤ (2*d.plan.C+1)*(1601*U) := by
  let x := fixedColumn d.start w.2.1.2.1 e
  have ha : |x.2.1| = d.start^2*|e.1| := by
    change |-e.1*d.start^2| = _
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg d.start),mul_comm]
  have hb : |x.2.2.1/d.plan.g| + ‖x.2.2.2‖ ≤ 1601*U := by
    have hg := d.plan.coupling
    rw [d.coupling] at hg ⊢
    exact stationary_price hg e hv
  have ht := z.walk.close_stationary z.initial rfl hb
  have hd : 0 ≤ ((d.rows b).series x).largest d.plan.J :=
    z.walk.pos.trans (((d.rows b).series x).le_largest (Nat.zero_le _))
  rw [ha] at ht
  exact (le_add_of_nonneg_right hd).trans ht

theorem Estimates.mass_weight (z : d.Estimates b C U e)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U) (h₀ : d.Begins b)
    (hc : d.plan.C ≤ C) (hu : 0 ≤ U) :
    massWeight A * |e.1| ≤ 4*(2*C+1)*(1601*U) := by
  obtain ⟨θ,hθ,hs⟩ := h₀.radius
  have hp := massWeight_start hθ
  rw [← hs] at hp
  refine (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans ?_
  rw [mul_assoc 4 _ |e.1|,mul_assoc 4 _ (1601*U)]
  exact mul_le_mul_of_nonneg_left ((z.mass_charge hv).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity))) (by norm_num)

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
