import Critical.AnnulusFreeGradientSparse
import Critical.JointOffMesh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)
local notation "r₀" => Real.sqrt (s.grid.t (i+1))


open Alarm.OffBall.Collar (ratio ratio_large)

def radiusPrice (s : Setup β) := 2 + 2 * (ratio s / (ratio s - 1))

theorem preceding_sum (s : Gauge W φ m B A) {k : ℕ} (hk : k < s.grid.k) :
    (∑ i ∈ Finset.range k, Real.sqrt (s.grid.t (i+1))) ≤
      ratio q.setup / (ratio q.setup - 1) * Real.sqrt (s.grid.t k) := by
  let a := ratio q.setup
  have ha : 1 < a := ratio_large _
  have hn := sub_pos.mpr ha
  have he (i : ℕ) (hi : i < k) :
      Real.sqrt (s.grid.t (i+1)) = a / (a - 1) *
        (Real.sqrt (s.grid.t (i+1)) - Real.sqrt (s.grid.t i)) := by
    have hh : Real.sqrt (s.grid.t (i+1)) = a * Real.sqrt (s.grid.t i) := by
      unfold a ratio
      rw [← s.grid.full i (Nat.lt_of_le_of_lt hi hk),
        Real.sqrt_mul (by have := q.setup.ratio; positivity)]
    rw [hh]
    field_simp
    ring
  rw [Finset.sum_congr (rfl : Finset.range k = Finset.range k) (fun i hi => he i (Finset.mem_range.mp hi))]
  rw [← Finset.mul_sum,Finset.sum_range_sub (fun n => Real.sqrt (s.grid.t n))]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
    (div_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans ha.le) hn.le)

theorem visible_sum (hk : k ≤ s.grid.k) (hr : 0 < r) (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b)
    (ht : Real.sqrt (s.grid.t k) ≤ 2*r) :
    (∑ i ∈ Finset.range k, visibleRadius s k i r b) ≤ radiusPrice q.setup * r := by
  have ha : 1 < ratio q.setup := ratio_large _
  have hp := sub_pos.mpr ha
  have hq : 0 ≤ ratio q.setup / (ratio q.setup - 1) :=
    div_nonneg (by linarith only [ha]) hp.le
  cases k with
  | zero =>
    rw [Finset.sum_range_zero,radiusPrice]
    positivity
  | succ k =>
    have hn := preceding_sum s hk
    have hs : Real.sqrt (s.grid.t k) ≤ 2*r :=
      (Real.sqrt_le_sqrt (s.grid.step k hk).1).trans ht
    have hh := hn.trans (mul_le_mul_of_nonneg_left hs hq)
    have hc : (k:ℝ) * (r/b) ≤ r := by
      rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < b),mul_comm r]
      apply mul_le_mul_of_nonneg_right _ hr.le
      exact (Nat.cast_le.mpr (Nat.le_succ k)).trans hb'
    have he (i : ℕ) (hi : i ∈ Finset.range k) :
        visibleRadius s (k+1) i r b = Real.sqrt (s.grid.t (i+1)) + r/b :=
      if_pos (Nat.succ_lt_succ (Finset.mem_range.mp hi))
    rw [Finset.sum_range_succ,Finset.sum_congr rfl he,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,radiusPrice]
    rw [visibleRadius,if_neg (lt_irrefl _)]
    linarith only [hh,hc]

end Gauge.Room
end Critical.Shield.Method.Vary
