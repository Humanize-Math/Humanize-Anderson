import Critical.OriginMaskBudget

/-! Any fixed polynomial cost is absorbed by the earlier-cell
activation probability, uniformly over the allowed starting mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originNoiseBillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {σ : ℝ}

theorem bill_exp (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), Fit N A θ → ∀ j < s.grid.k,
    s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    h.Activation j (Real.exp (-b*A)) →
    (∫ z, h.totalBill (Tangent.Radii.radius N A θ 0) j z ∂ν₀) ≤ Real.exp (-(b/2)*A) := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (2+amplification m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2+d:ℕ):ℝ) (b/2) (by positivity)).const_mul
    (maskPrice m * startFactor B^(2+d))
  rw [mul_zero] at he
  obtain ⟨U,hU⟩ := eventually_atTop.1 (he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop U] with N hn
  intro A θ s w h p j hj ht ha
  have hh := hU A (hn.trans p.low)
  rw [Real.rpow_natCast] at hh
  let σ := Tangent.Radii.radius N A θ 0
  have hσ : 0 ≤ σ^2/s.startTime := div_nonneg (sq_nonneg _) s.startTime_pos.le
  have hp := maskPrice_nonneg m
  have hm := amplification_nonneg m
  have h₀ := q.setup.ratio
  have ht' : (1+q.setup.g)^j ≤ σ^2 / s.startTime := by
    rw [le_div_iff₀ s.startTime_pos,mul_comm,← power_prefix s hj]
    exact ht
  have hg : (2+amplification m)^j ≤ (σ^2 / s.startTime)^d := by
    refine (pow_le_pow_left₀ (by positivity) hd.le j).trans ?_
    rw [← pow_mul,mul_comm d j,pow_mul]
    exact pow_le_pow_left₀ (by positivity) ht' d
  refine (h.totalBill_bound hj.le ha (Real.exp_pos _).le σ).trans ?_
  calc
    _ ≤ maskPrice m * (σ^2/s.startTime)^2 * Real.exp (-b*A) * (σ^2/s.startTime)^d :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = maskPrice m * (σ^2/s.startTime)^(2+d) * Real.exp (-b*A) := by rw [pow_add]; ring
    _ ≤ maskPrice m * (startFactor B*A)^(2+d) * Real.exp (-b*A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hσ (radius_ratio s p) _) hp) (Real.exp_pos _).le
    _ ≤ Real.exp (-(b/2)*A) := by
      have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(b/2)*A)).le
      rw [one_mul] at hh'
      rw [show -b*A = -(b/2)*A + -(b/2)*A by ring,Real.exp_add,mul_pow]
      exact le_trans (le_of_eq (by ring)) hh'


theorem bill_weighted (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b)
    {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), Fit N A θ → ∀ j < s.grid.k,
    s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    h.Activation j (Real.exp (-b*A)) →
    (∫ z, h.totalBill (Tangent.Radii.radius N A θ 0) j z ∂ν₀) * (C*root N^k) ≤ 1/100 := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑k:ℝ) (b/2)
    (by positivity)).const_mul C
  rw [mul_zero] at he
  obtain ⟨U,hU⟩ := eventually_atTop.1 (he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100)))
  filter_upwards [bill_exp W φ m B hb,eventually_ge_atTop U] with N hN hn
  intro A θ s w h p j hj ht ha
  have hh := hU A (hn.trans p.low)
  rw [Real.rpow_natCast] at hh
  have hx : 1 ≤ root N := Real.one_le_rpow p.positive.le (by norm_num)
  have hl := (le_self_pow₀ hx (by decide : 100 ≠ 0)).trans
    ((hundred (zero_lt_one.trans p.positive)).le.trans p.low)
  have hx' := zero_le_one.trans hx
  refine le_trans (mul_le_mul (hN h p j hj ht ha)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx' hl k) hc)
    (by positivity) (Real.exp_pos _).le) ?_
  exact le_trans (le_of_eq (by ring)) hh

end Room
end Gauge
end Critical.Shield.Method.Vary
