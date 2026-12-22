import PaperAlignment.ShapeChordInsertion
import Critical.OriginJetWaveCost
import PaperAlignment.ShapeChordRegion

/-! Uniform integrated price of the differentiated wave on the good
set, with the full Gaussian contraction subtracted. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance chordWaveRateOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem signed_bill_rate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} (s : Gauge W φ m B A), Fit N A θ →
    ∀ j < s.grid.k, s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    let R := (root N)^(-105:ℤ)
    let R' := 2*allowance β A*Real.exp (-(β/2)*A)
    (R+R)+signedGain m j*(R'+R') ≤ (root N)^(-104:ℤ) := by
  let G := crudeGain m / gateRate m switch_exists.choose
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((allowance_top q.beta).eventually (eventually_ge_atTop G))
  have hb := q.beta
  filter_upwards [shape_gain_allowance W m B,eventually_ge_atTop L,
      short_exp (by positivity : 0 < β/4),grows.eventually (eventually_ge_atTop (6:ℝ))]
    with N hg hn hs hx
  intro φ A θ s p j hj ht R R'
  let X := allowance β A
  have hp := s.pos
  have hy : 0 < X := Real.exp_pos _
  have hx' : 1 ≤ root N := by linarith only [hx]
  have hw := zero_lt_one.trans_le hx'
  have h₀ : signedGain m j ≤ X^2 := by
    rw [sq]
    exact mul_le_mul (hL A (hn.trans p.low)) (hg s p j hj ht)
      (pow_nonneg (add_nonneg zero_le_one (chordGain_nonneg m)) j) hy.le
  have hu : X^3 * Real.exp (-(β/2)*A) ≤ R := by
    refine le_trans ?_ ((hs p.low).le.trans
      (zpow_le_zpow_right₀ hx' (by decide : (-200:ℤ) ≤ -105)))
    unfold X allowance
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    norm_num
    linarith only [mul_pos hb hp]
  have hr : 0 ≤ R := by unfold R; positivity
  have hr' : 0 ≤ R' := by unfold R'; have : 0 < allowance β A := hy; positivity
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₀ (add_nonneg hr' hr'))).trans ?_
  have hi := mul_le_mul_of_nonneg_left hx hr
  have he : R*root N = root N ^ (-104:ℤ) := by
    unfold R
    rw [← zpow_add_one₀ hw.ne']
    rfl
  change _ + X^2*((2*X*Real.exp (-(β/2)*A))+(2*X*Real.exp (-(β/2)*A))) ≤ _
  linarith only [hu,hi,he]

end Room
end Gauge
end Critical.Shield.Method.Vary
end