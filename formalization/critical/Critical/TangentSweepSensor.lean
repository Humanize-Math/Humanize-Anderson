import Critical.TangentSweepFrozen
import Critical.TangentSweepIncrement
import Critical.TransitFineWall

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepSensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot


open Slice
namespace Room

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (V : UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "ht₀" => stamp_pos s i


def SweepSharp (s : Gauge W φ m B A) : Prop :=
  ∀ {w} (h : s.Room w) {j} (hj : j < s.grid.k), ∀ z v D x,
    ‖h.vectorRate j z v D x - h.sensorInserted hj z v D x‖ ≤
      Real.exp (-(heatReserve m)*A)*(‖kinetic v.2.1‖+‖D‖)

theorem sweep_sharp (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {b : ℝ} (hb : 0 < b) (K : ℝ)
    (hu : uniformWidth W φ m B hb K ≤ m.C)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) (h : Alarm.Family m) :
    ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A), SweepSharp s := by
  obtain ⟨_,_,hd⟩ := uniform_window W φ m B hb K hu hl h
  filter_upwards [hd 0 0] with A he s
  obtain ⟨ε,D,κ,l,_,hr⟩ := he s
  intro w h j hj z v D x
  exact hr.sensor_comp h hj z v D x

def sweepResidue (m : Method q.setup) (A : ℝ) (v : Input) (V : UnitTorusOperator) :=
   Real.exp (-(heatReserve m)*A)*(‖kinetic v.2.1‖+‖V‖)

def sweepEntry (K : ℝ) :=
  sweepResidue m A v V / t₁ + (sweepCost s K)^2*h.sweepMass hi z v V

theorem sweepEntry_nonneg (K : ℝ) : 0 ≤ h.sweepEntry hi z v V K := by
  have := s.grid.pos (i+1)
  have := h.sweepMass_nonneg hi z v V
  unfold sweepEntry sweepResidue
  positivity

include hj in
theorem sweep_sensor (hw : Wall s K) (hs : SweepSharp s) (hl : i ≤ j) (x : UnitTorus) :
    |h.maskRate j z v V x| ≤ t₀*(responseGain m * h.sweepEntry hi z v V K) := by
  have ht := s.grid.pos (j+1)
  have ht' := s.grid.pos (i+1)
  have hv := h.sweepEntry_nonneg hi z v V K
  rw [mul_left_comm]
  refine h.local_sensor z v V (mul_nonneg ht.le hv) _ (fun y _ => ?_)
  have hu : ‖h.sensorInserted hj z v V y‖ ≤ t₀*((sweepCost s K)^2*h.sweepMass hi z v V) := by
    rw [pi_norm_le_iff_of_nonempty]
    intro a
    rw [Real.norm_eq_abs]
    exact h.sweep_frozen hj hi z v V hw.size hw.high hw.leak hl (hw.heated h hl hj z y a)
  refine (show ‖h.vectorRate j z v V y‖ ≤
      ‖h.vectorRate j z v V y - h.sensorInserted hj z v V y‖ +
      ‖h.sensorInserted hj z v V y‖ from by
    simpa only [sub_add_cancel] using norm_add_le
      (h.vectorRate j z v V y - h.sensorInserted hj z v V y)
      (h.sensorInserted hj z v V y)).trans ?_
  unfold sweepEntry
  rw [mul_add]
  refine add_le_add ((hs h hj z v V y).trans ?_) hu
  rw [← mul_div_assoc,le_div_iff₀ ht',mul_comm _ (t₁)]
  exact mul_le_mul_of_nonneg_right (s.grid.increasing (Nat.succ_le_succ hl) hj) (by positivity)

end Room
end Gauge
end Critical.Shield.Method.Vary
