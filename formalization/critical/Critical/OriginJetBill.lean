import Critical.OriginMaskBudget

/-! A pointwise bound on insertion charges for treating the
unbounded derivative on the exceptional large-field set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originJetBillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem bill_point (hj : j ≤ s.grid.k) (z : ℕ → Ω)
    (σ : ℝ) {l : ℕ} (hl : l < j) :
    h.bill σ l z ≤
      maskPrice m * (σ^2/s.startTime)^2 * (1+amplification m)^l := by
  let V := maskPrice m*(1+amplification m)^l*σ^4
  have hc := maskPrice_nonneg m
  have hh := amplification_nonneg m
  have hv : 0 ≤ V := by unfold V; positivity
  have he (i) : (h.alarmCell l i).indicator (fun _ => V) z ≤ V := by
    by_cases hz : z ∈ h.alarmCell l i <;> simp [hz,hv]
  have ht := hl.trans_le hj
  have h₀ := s.startTime_pos
  have hn := s.grid.pos (l+1)
  have hi := s.grid.first (l+1) ht
  have hu : Real.sqrt (s.grid.t (l+1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ ht).trans_eq (one_pow _).symm⟩
  have hb := Seed.count_small hn ((s.grid.tiles l).number (Real.sqrt_pos.mpr hn) hu)
  have hd : ((s.grid.tiles l).n:ℝ) ≤ 1/s.startTime^2 :=
    (le_div_iff₀ (sq_pos_of_pos h₀)).mpr
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le hi 2) (Nat.cast_nonneg _)).trans hb)
  unfold bill
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hd hv).trans_eq (by unfold V; ring)

theorem totalBill_point (hj : j ≤ s.grid.k) (z : ℕ → Ω)
    (σ : ℝ) :
    h.totalBill σ j z ≤
      maskPrice m * (σ^2/s.startTime)^2 * (2+amplification m)^j := by
  have hc := maskPrice_nonneg m
  have hn := amplification_nonneg m
  have hh (n : ℕ) :
      ∑ l ∈ Finset.range n, (1+amplification m)^l ≤ (2+amplification m)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]
      have h' := pow_le_pow_left₀ (by positivity : 0 ≤ 1+amplification m)
        (by linarith : 1+amplification m ≤ 2+amplification m) n
      linarith only [ih,h',mul_nonneg (pow_nonneg (show 0 ≤ 2+amplification m by positivity) n) hn]
  unfold totalBill
  refine (Finset.sum_le_sum (fun l hl => h.bill_point hj z σ (Finset.mem_range.mp hl))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hh j) (by positivity)

theorem bill_ceiling (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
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
  intro A θ s w h p j hj ht z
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
