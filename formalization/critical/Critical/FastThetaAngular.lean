import Critical.FastThetaSymmetry
import Critical.FastKinetic

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaAngularOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}

open Trajectory.Body

def trMark (L : Coordinates.Kinetic) := ∑ i : Fin 4, L (index i i)

theorem trMark_le (L : Coordinates.Kinetic) : |trMark L| ≤ 4*‖L‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, ‖L‖ := by
      exact Finset.sum_le_sum fun i _ =>
        (Real.norm_eq_abs _).ge.trans (norm_le_pi_norm _ _)
    _ = _ := by simp

def angle (t : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  t*metricSymbol L k*freeHeatSymbol t (massiveFrequency 1 k)

theorem angle_sum (ht : 0 < t) (L : Coordinates.Kinetic) :
    HasSum (angle t L) (trMark L / 4 * radialSum t) := by
  have hh (i j : Fin 4) :
      HasSum (moment t i j) (if i = j then radialSum t / 4 else 0) := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,← moment_diag ht i]
      exact (moment_sum ht i i).hasSum
    rw [if_neg h,← moment_zero (t := t) h]
    exact (moment_sum ht i j).hasSum
  have hc : (∑ i, ∑ j, L (index i j)*(if i=j then radialSum t / 4 else 0)) =
      trMark L / 4 * radialSum t := by
    simp [mul_ite,trMark,← Finset.sum_mul]
    ring
  rw [← hc]
  refine (hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ =>
      (hh i j).mul_left (L (index i j))).congr_fun fun k => ?_
  simp only [angle,metricSymbol,Modes.matrixForm,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold moment
  ring

theorem angle_rate (ht : 0 < t) (hu : t ≤ 1/4) (L : Coordinates.Kinetic) :
    |t^2*(∑' k, angle t L k) - trMark L/2*continuum| ≤ spreadCost*Real.sqrt t*‖L‖ := by
  rw [(angle_sum ht L).tsum_eq,show t^2*(trMark L/4*radialSum t) - trMark L/2*continuum =
      (t^2*radialSum t-2*continuum)*(trMark L/4) by ring,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have := spreadCost_pos
  exact mul_le_mul (radial_rate ht hu) ((div_le_iff₀' (by norm_num : (0:ℝ)<4)).mpr
    (trMark_le L)) (by positivity) (by positivity)

end Critical.LinearFlow.Meter.Trace
