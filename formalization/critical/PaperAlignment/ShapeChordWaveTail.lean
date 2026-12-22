import Critical.OriginJetBillCost
import PaperAlignment.ShapeChordUniformLayer

/-! Uniform integrated price of the differentiated wave on the good
set, with the full Gaussian contraction subtracted. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance chordWaveTailOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.FinitePart
theorem all_jet_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    Paid (ν₁) (tailField ψ (Seed.copy W 0) h.data.i h.data.g D) (Real.exp (-4*A)) := by
  obtain ⟨D,hD,ht⟩ := tail_integrated ψ (Seed.copy W 0)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop (16416:ℝ),eventually_ge_atTop D,
    eventually_ge_atTop (2*(ψ.radius+3))] with N hn hd hk
  intro φ A θ s w h hw p
  have hl := p.low.trans hw.1
  have he : N ≤ h.data.i.length := hl.trans (record_length h.pos w.2.1).ge
  have hu := he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hi := Charge.point_clear ψ (hk.trans hl) h.data
  have hr := ht (p.positive.le.trans he) (hn.trans hu) hi h.data.g_positive
    (h.plate_strength hw p).2.2
  refine hr.raise ?_
  rw [← mul_one_div,Seed.inv_sq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd.trans hu)
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have ha : A ≤ h.data.i.length := hw.1.trans (record_length h.pos w.2.1).ge
  linarith only [ha,s.pos]

theorem all_bill_ceiling (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), Fit N A θ → ∀ j < s.grid.k,
    s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    ∀ z,
    h.totalBill (Tangent.Radii.radius N A θ 0) j z ≤ Real.exp A := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (2+amplification m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2+d:ℕ):ℝ) 1 (by positivity)).const_mul
    (maskPrice m * startFactor B^(2+d))
  rw [mul_zero] at he
  obtain ⟨U,hU⟩ := eventually_atTop.1 (he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop U] with N hn
  intro φ A θ s w h p j hj ht z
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
  refine (h.totalBill_point hj.le z σ).trans ?_
  calc
    _ ≤ maskPrice m * (σ^2/s.startTime)^2 * (σ^2/s.startTime)^d :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = maskPrice m * (σ^2/s.startTime)^(2+d) := by rw [pow_add]; ring
    _ ≤ maskPrice m * (startFactor B*A)^(2+d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ (radius_ratio s p) _) hp
    _ ≤ Real.exp A := by
      rw [neg_mul,one_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
        one_mul] at hh
      rw [mul_pow,← mul_assoc]
      exact hh

end Room
end Gauge
end Critical.Shield.Method.Vary
