import Critical.OriginPointReal
import Critical.OriginFieldSample

/-! Initial mass and kinetic rows with arbitrary tolerances. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance initialSmallInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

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
theorem bill_at {δ : ℝ} (hδ : 0 < δ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b)
    {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), Fit N A θ → ∀ j < s.grid.k,
    s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    h.Activation j (Real.exp (-b*A)) →
    (∫ z, h.totalBill (Tangent.Radii.radius N A θ 0) j z ∂ν₀) * (C*root N^k) ≤ δ := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑k:ℝ) (b/2)
    (by positivity)).const_mul C
  rw [mul_zero] at he
  obtain ⟨U,hU⟩ := eventually_atTop.1 (he.eventually (ge_mem_nhds hδ))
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

theorem lift_at {δ : ℝ} (hδ : 0 < δ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {m : Method q.setup} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ → w.2.1.2.1^2*N ≤ 64 →
    ∀ j ≤ s.grid.k, let t := Tangent.Radii.radius N A θ 0 ^ 2
                    let L := h.liftCost j (Real.exp (-b*A)) t
                    (1/t)*(4*t*L*(2+L)) ≤ δ := by
  let C := 1600*liftFactor q B^9*(8*Real.sqrt (Outer.energyPrice φ)+128*|J|+1)
  filter_upwards [layer_control (W := W) (φ := φ) q B hb,
    grows.eventually (eventually_ge_atTop (16:ℝ)),grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2000*C)),grows.eventually (eventually_ge_atTop (12*C/δ))] with N hN h₁ h₂ h₃ h₄
  intro A θ m s w h hp p hq j hj t L
  have hn := zero_lt_one.trans p.positive
  obtain ⟨hl,hu⟩ := Plate.limits hp (hn.le.trans p.low)
  have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
  have ht : 0 < t := sq_pos_of_pos (p.pos (Nat.zero_le _))
  obtain ⟨h₀,hc⟩ := h.lift_rate hp p (small p hl hu h₁ h₂ hg hq) hq rfl
    (hN h p.low hl ht j hj)
  change 0 ≤ L at h₀
  change L*root N^10 ≤ C at hc
  have hx : 1 ≤ root N := by linarith only [h₁]
  have hl' : L ≤ 1/2000 := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hx)
    linarith only [hc,h₃,mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide : (10:ℕ) ≠ 0)) h₀]
  rw [show (1/t)*(4*t*L*(2+L)) = 4*L*(2+L) by field_simp; ring]
  have hi := (div_le_iff₀ hδ).mp h₄
  have hh : 12*L ≤ δ := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hx)
    linarith only [hc,hi,mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide : (10:ℕ) ≠ 0)) h₀]
  linarith only [h₀,hh,mul_le_mul_of_nonneg_left hl' h₀]

end Room
end Gauge
end Critical.Shield.Method.Vary
