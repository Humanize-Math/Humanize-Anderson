import Critical.TransitHeatDiscount
import Critical.TransitHeatLast
import Critical.PivotSchedule

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatTileIndexInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem late_tile (d : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {y : ℝ} (_p : s.Shot y), -A/100 ≤ y →
      ∃ j, s.grid.firstFace y = j+1 ∧ y ∈ s.grid.arc (j+1) ∧
        A^d*s.grid.t 0 ≤ s.grid.t (j+1) := by
  filter_upwards [Room.polynomial_margin 2 d (by norm_num : (1:ℝ) < 2)] with A ha s y p hy
  have hp := s.pos
  have h₀ : s.grid.t 0 ≤ Real.exp (-2*A) := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (s.initial_radius.trans
      (div_le_self (Real.exp_pos _).le (by norm_num))) 2
    rwa [Real.sq_sqrt (s.grid.pos _).le,← Real.exp_nat_mul,
      show (2:ℕ)*( -A:ℝ) = -2*A by push_cast; ring] at hh
  have hg : 2*A^d*s.grid.t 0 < Real.exp (2*y) := by
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 2*A^d)).trans ha) ?_
    exact Real.exp_lt_exp.mpr (by linarith only [hp,hy])
  let k := s.grid.firstFace y
  have hk : k ≤ s.grid.k := p.bound
  have ht : Real.exp (2*y) ≤ s.grid.t (min (k+1) s.grid.k) := by
    have hh : RealAxis.HeatSymbol.time (-y) ≤ RealAxis.HeatSymbol.time (-s.grid.logPoint (k+1)) := by
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr p.arc.2) _
    rw [Mesh.logPoint_time,RealAxis.HeatSymbol.time,neg_neg,← Real.exp_nat_mul] at hh
    simpa only [Nat.cast_ofNat] using hh
  have hu : s.grid.t (min (k+1) s.grid.k) ≤ 2*s.grid.t k := by
    rcases hk.eq_or_lt with he|hl
    · rw [he,min_eq_right (Nat.le_succ _)]
      linarith only [s.grid.pos s.grid.k]
    rw [min_eq_left hl]
    exact (s.grid.step k hl).2.trans (mul_le_mul_of_nonneg_right
      (by linarith only [q.setup.step,q.setup.small]) (s.grid.pos _).le)
  have he : A^d*s.grid.t 0 < s.grid.t k := by linarith only [hg,ht,hu]
  rcases Nat.eq_zero_or_pos k with h|h
  · rw [h] at he
    exact False.elim (not_le_of_gt he (le_mul_of_one_le_left (s.grid.pos _).le
      (one_le_pow₀ (by linarith only [s.large] : 1 ≤ A))))
  refine ⟨k-1,(Nat.sub_add_cancel h).symm,?_,?_⟩
  · rw [Nat.sub_add_cancel h]
    exact p.arc
  rw [Nat.sub_add_cancel h]
  exact he.le


end Gauge
end Critical.Shield.Method.Vary
