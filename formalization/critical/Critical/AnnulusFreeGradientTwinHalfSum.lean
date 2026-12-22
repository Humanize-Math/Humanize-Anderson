import Critical.AnnulusFreeGradientRows
import Critical.AnnulusFreeGradientSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientTwinHalfSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Spatial.Fourth Shot Spatial.Gate
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}

variable {v : V}


variable {c : ℝ}




variable {j : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "r₁" => Real.sqrt (τ)
local notation "σ₀" => s.grid.t (i+1)


open Alarm.OffBall.Collar (ratio ratio_large)

def halfScaleBound (q : Plan β) :=
  Real.sqrt (ratio q.setup) / (Real.sqrt (ratio q.setup)-1)

theorem halfScaleBound_pos (q : Plan β) : 0 < halfScaleBound q := by
  have he : 1 < Real.sqrt (ratio q.setup) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (ratio_large q.setup)
  exact div_pos (zero_lt_one.trans he) (sub_pos.mpr he)

/-- Geometric summation after interpolation with the thin active set. -/
theorem half_preceding (s : Gauge W φ m B A) (hj : j < s.grid.k) :
    (∑ i ∈ Finset.range j, Real.sqrt (Real.sqrt (s.grid.t (i+1)))) ≤
      halfScaleBound q * Real.sqrt (Real.sqrt (s.grid.t j)) := by
  let a := Real.sqrt (ratio q.setup)
  have ha : 1 < a := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (ratio_large q.setup)
  have hn := sub_pos.mpr ha
  have he (i : ℕ) (hi : i < j) :
      Real.sqrt (Real.sqrt (s.grid.t (i+1))) = a / (a - 1) *
        (Real.sqrt (Real.sqrt (s.grid.t (i+1))) - Real.sqrt (Real.sqrt (s.grid.t i))) := by
    have hh : Real.sqrt (s.grid.t (i+1)) = ratio q.setup * Real.sqrt (s.grid.t i) := by
      unfold ratio
      rw [← s.grid.full i (Nat.lt_of_le_of_lt hi hj),
        Real.sqrt_mul (by have := q.setup.ratio; positivity)]
    rw [hh,Real.sqrt_mul (zero_le_one.trans (ratio_large q.setup).le)]
    change a * _ = _
    field_simp
    ring
  rw [Finset.sum_congr (rfl : Finset.range j = Finset.range j) (fun i hi => he i (Finset.mem_range.mp hi))]
  rw [← Finset.mul_sum,Finset.sum_range_sub (fun n => Real.sqrt (Real.sqrt (s.grid.t n)))]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
    (halfScaleBound_pos q).le

theorem half_fraction (s : Gauge W φ m B A) (hj : j < s.grid.k) :
    (∑ i ∈ Finset.range j, Real.sqrt (scaleFraction s i j)) ≤ halfScaleBound q := by
  have ht := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
  unfold scaleFraction diameterAt
  simp_rw [Real.sqrt_div (Real.sqrt_nonneg _)]
  rw [← Finset.sum_div,div_le_iff₀ ht]
  exact (half_preceding s hj).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (s.grid.step j hj).1)) (halfScaleBound_pos q).le)

theorem half_remainder (s : Gauge W φ m B A) (hj : j < s.grid.k)
    (hb : (j:ℝ) * Real.sqrt (1/b) ≤ 1) :
    (∑ i ∈ Finset.range j, Real.sqrt (scaleFraction s i j + 1/b)) ≤ halfScaleBound q + 1 := by
  have subadd (x y : ℝ) : Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
    have leq (t : ℝ) : t ≤ (Real.sqrt t)^2 := by
      rcases le_total t 0 with ht|ht
      · exact ht.trans (sq_nonneg _)
      · exact (Real.sq_sqrt ht).ge
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [leq x,leq y,mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  refine (Finset.sum_le_sum (s:=Finset.range j) fun i _ =>
    subadd (scaleFraction s i j) (1/b)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact add_le_add (half_fraction s hj) hb

end Gauge.Room
end Critical.Shield.Method.Vary
