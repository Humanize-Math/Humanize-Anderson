import Critical.TangentThirdClean
import Critical.TangentFourthPlan
import Critical.TangentThirdTree

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thirdPlateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem span_control (hx : 2 ≤ root N) (p : Fit N A θ) :
    root N ≤ A ∧ Scale (root N) 101 A := by
  have hn := zero_lt_one.trans p.positive
  have h₀ := zero_lt_two.trans_le hx
  have h₁ := one_le_two.trans hx
  constructor
  · apply le_trans _ p.low
    simpa only [pow_one] using (pow_le_pow_right₀ h₁ (by decide : (1:ℕ) ≤ 100) |>.trans_eq
      (hundred hn))
  · refine ⟨hx,hn.le.trans p.low,p.high.trans ?_⟩
    rw [show (101:ℤ)=↑(101:ℕ) by decide,zpow_natCast,pow_succ,hundred hn,mul_comm]
    exact mul_le_mul_of_nonneg_left hx hn.le

theorem plate_weak {t : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hp : Scale t 3 (prefactor s (time (-y))))
    (hm : Scale t (-94) (time (-y)*|h.data.c-1|)) :
    let a := h.contact hj.le hy
    Weak a t h.data.c ∧ a.S*|h.data.c-1| ≤ (t^(-44:ℤ))^2 := by
  intro a
  have ht := a.positive
  have hv (z) : a.S*‖a.bare z‖ ≤ prefactor s a.S := by
    exact (le_div_iff₀' ht).mp (h.bare_smooth hj hy 0 (by simp [squareSum,periodicFrequency]) z).zero
  have hb : Scale t 3 β⁻¹ := hp.shrink (by have := q.beta; positivity) (prefactor_le s ht).2.1
  refine ⟨⟨fun z => ?_,fun z => ?_,?_⟩,?_⟩
  · have hh := hv z
    rw [Contact.bare,norm_neg] at hh
    exact hh.trans (hp.widen (by decide : (3:ℤ) ≤ 10)).le
  · have hg : ‖a.G z‖ ≤ a.S/β := (a.solve z).choose_spec.2
    refine le_trans (b := ‖a.G z‖*‖a.bare z‖) (norm_mul_le _ _) ?_
    have hb' := hb.mul (hp.shrink (mul_nonneg ht.le (norm_nonneg _)) (hv z))
    exact (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans
      ((le_of_eq (by ring)).trans (hb'.widen (by decide : (3:ℤ)+3 ≤ 10)).le)
  · simpa only [zpow_zero] using (hm.widen (by decide : (-94:ℤ) ≤ 0)).le
  · rw [← zpow_natCast (t^(-44:ℤ)), ← zpow_mul]
    exact (hm.widen (by decide : (-94:ℤ) ≤ (-44)*↑(2:ℕ))).le

end Room
end Gauge
end Critical.Shield.Method.Vary
