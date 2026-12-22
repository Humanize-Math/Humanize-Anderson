import Critical.OriginVelocityRate
import Critical.OriginMaskBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovBudgetTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}


namespace Room
open Outer.Modulation Shot
variable (h : s.Room w)


theorem radius_cover (s : Gauge W φ m B A) (p : Fit N A θ)
    (hA : 4 ≤ A) (hf : startFactor B ≤ A) :
    let σ := Tangent.Radii.radius N A θ 0
    A^2*σ/4 + 2*σ < A^4 * Real.sqrt s.startTime := by
  intro σ
  have ha := s.pos
  have hs := s.startTime_pos
  have hh : σ ≤ A*Real.sqrt s.startTime := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt hs.le,← div_le_iff₀ hs,sq A]
    exact (radius_ratio s p).trans (mul_le_mul_of_nonneg_right hf ha.le)
  calc
    _ ≤ A^2*(A*Real.sqrt s.startTime)/4 + 2*(A*Real.sqrt s.startTime) := by gcongr
    _ = (A^3/4+2*A)*Real.sqrt s.startTime := by ring
    _ < _ := by
      have hm : 2*A ≤ A^3 := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hA]) ha.le
      exact mul_lt_mul_of_pos_right (by
        linarith only [hm,mul_le_mul_of_nonneg_right hA (pow_nonneg ha.le 3),pow_pos ha 3])
        (Real.sqrt_pos.mpr hs)

theorem padded (s : Gauge W φ m B A) (hj : j < s.grid.k)
    (hc : m.dependency ≤ A) (hs : 0 < σ) (ht : s.grid.t j ≤ σ^2) :
    m.cost s.grid ⌊A⌋₊ j ≤ A^2*σ := by
  cases j with
  | zero =>
    rw [Method.cost,Finset.range_zero,Finset.sum_empty]
    positivity
  | succ k =>
    refine (m.cost_bound s.grid s.rolling_good.2.1.1 k (Nat.lt_of_succ_lt hj)).trans ?_
    rw [sq A]
    exact mul_le_mul (mul_le_mul hc (Nat.floor_le s.pos.le) (Nat.cast_nonneg _) s.pos.le)
      (Real.sqrt_le_iff.mpr ⟨hs.le,ht⟩) (Real.sqrt_nonneg _) (mul_nonneg s.pos.le s.pos.le)

theorem velocity_allowance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A), Fit N A θ →
    ∀ j < s.grid.k, s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    (1+amplification m)^j ≤ allowance β A := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1+amplification m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  obtain ⟨U,hU⟩ := eventually_atTop.1 (allowance_poly q.beta (startFactor B ^ d) d)
  filter_upwards [eventually_ge_atTop U] with N hn
  intro A θ s p j hj ht
  have hm := amplification_nonneg m
  have h₀ := q.setup.ratio
  have ht' : (1+q.setup.g)^j ≤ Tangent.Radii.radius N A θ 0 ^ 2 / s.startTime := by
    rw [le_div_iff₀ s.startTime_pos,mul_comm,← power_prefix s hj]
    exact ht
  refine (pow_le_pow_left₀ (by positivity) hd.le j).trans ?_
  rw [← pow_mul,mul_comm d j,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (ht'.trans (radius_ratio s p)) d).trans (by
    rw [mul_pow]
    exact hU A (hn.trans p.low))

end Room
end Gauge
end Critical.Shield.Method.Vary

