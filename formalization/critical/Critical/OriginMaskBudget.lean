import Critical.OriginMaskBill

/-! The length of the initial mesh prefix is at most logarithmic
in the macroscopic length. Consequently every fixed amplification
factor of the mask derivative costs at most a polynomial. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMaskBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Charge
variable {σ : ℝ}

def startFactor (B : ℝ) := 8*((2+1)+B+1)*Real.exp 2

theorem radius_ratio (s : Gauge W φ m B A) (p : Fit N A θ) :
    Tangent.Radii.radius N A θ 0 ^ 2 / s.startTime ≤ startFactor B*A := by
  let i := (record s.pos 0).i
  let σ := Tangent.Radii.radius N A θ 0
  have hn := zero_lt_one.trans p.positive
  have hx : 1 ≤ root N := Real.one_le_rpow p.positive.le (by norm_num)
  have he : σ ≤ i.ε * root N := by
    unfold i
    rw [record_scale]
    exact p.first.2
  have hs : σ^2 ≤ i.ε^2*A := by
    refine (pow_le_pow_left₀ (p.pos (Nat.zero_le _)).le he 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hx (by decide : 2 ≤ 100)).trans
      ((hundred hn).le.trans p.low)) (sq_nonneg _)
  have hi := i.positive
  have hb := (s.start 0).hb
  have ht : 1/s.startTime ≤ startFactor B * (1/i.ε^2) :=
    (micro_compare (by norm_num : (0:ℝ) ≤ 2+1) hb i).trans_eq (mul_comm _ _)
  rw [← mul_one_div]
  exact (mul_le_mul hs ht (one_div_nonneg.mpr s.startTime_pos.le)
    (mul_nonneg (sq_nonneg _) s.pos.le)).trans_eq (by field_simp; ring)

theorem power_prefix (s : Gauge W φ m B A) (hj : j < s.grid.k) :
    s.grid.t j = s.startTime*(1+q.setup.g)^j := by
  induction j with
  | zero => rw [pow_zero,mul_one]; exact s.grid.start
  | succ l ih =>
    rw [← s.grid.full l hj,ih (Nat.lt_of_succ_lt hj),pow_succ]
    ring

theorem bill_budget (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), Fit N A θ → ∀ j < s.grid.k,
    s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    h.Activation j (Real.exp (-b*A)) →
    (∫ z, h.totalBill (Tangent.Radii.radius N A θ 0) j z ∂ν₀) ≤ 1/100 := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (2+amplification m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2+d:ℕ):ℝ) b hb).const_mul
    (maskPrice m * startFactor B^(2+d))
  rw [mul_zero] at he
  obtain ⟨U,hU⟩ := eventually_atTop.1 (he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100)))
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
    _ ≤ 1/100 := by rw [mul_pow]; exact le_trans (le_of_eq (by ring)) hh

end Room
end Gauge
end Critical.Shield.Method.Vary
