import Critical.FastThetaSlope
import Critical.MaskProbeAxes

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaSymmetryOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}

open Shield.Pulse
variable {i j : Fin 4}

theorem act_frequency (r : Axes) (k : I) :
    periodicFrequency 1 (r.act k) = r.act (periodicFrequency 1 k) := by
  ext i
  simp only [periodicFrequency,gridPoint,Axes.act]
  cases r.2 i <;> simp

theorem act_massive (r : Axes) (k : I) :
    massiveFrequency 1 (r.act k) = massiveFrequency 1 k := by
  rw [massiveFrequency,act_frequency,r.act_sq]
  rfl

def moment (t : ℝ) (i j : Fin 4) (k : I) :=
  t*(periodicFrequency 1 k i*periodicFrequency 1 k j)*freeHeatSymbol t (massiveFrequency 1 k)

theorem moment_abs (ht : 0 < t) (i j : Fin 4) (k : I) :
    |moment t i j k| ≤ radial t k := by
  have hh (r : Fin 4) : (periodicFrequency 1 k r)^2 ≤ frequency k :=
    Finset.single_le_sum (f := fun m => (periodicFrequency 1 k m)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [moment,radial,abs_mul,abs_mul,abs_mul,abs_of_pos ht,
    abs_of_pos (show 0 < freeHeatSymbol t (massiveFrequency 1 k) from Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ht.le) (Real.exp_pos _).le
  nlinarith only [hh i,hh j,sq_abs (periodicFrequency 1 k i),sq_abs (periodicFrequency 1 k j),
    sq_nonneg (|periodicFrequency 1 k i|-|periodicFrequency 1 k j|)]

theorem moment_sum (ht : 0 < t) (i j : Fin 4) : Summable (moment t i j) :=
  Summable.of_norm_bounded (radial t) (radial_sum ht) fun k => by rw [Real.norm_eq_abs]; exact moment_abs ht i j k

theorem moment_zero (h : i ≠ j) : (∑' k, moment t i j k) = 0 := by
  let r : Axes := (Equiv.refl _,fun l => decide (l=i))
  have hh : (fun k : I => moment t i j ((r.equiv ℤ) k)) = fun k => -moment t i j k := by
    funext k
    change moment t i j (r.act k) = _
    rw [moment,act_frequency,act_massive]
    simp [moment,r,Axes.act,h.symm]
  have hm := (r.equiv ℤ).tsum_eq (moment t i j)
  rw [hh,tsum_neg] at hm
  linarith only [hm]

theorem moment_swap (i j : Fin 4) : (∑' k, moment t i i k) = ∑' k, moment t j j k := by
  let r : Axes := (Equiv.swap i j,fun _ => false)
  rw [← (r.equiv ℤ).tsum_eq (moment t i i)]
  refine tsum_congr fun k => ?_
  change moment t i i (r.act k) = _
  rw [moment,act_frequency,act_massive]
  simp [moment,r,Axes.act]

theorem moment_diag (ht : 0 < t) (i : Fin 4) :
    (∑' k, moment t i i k) = radialSum t / 4 := by
  have h (j : Fin 4) : HasSum (moment t j j) (∑' k, moment t i i k) := by
    rw [moment_swap i j]
    exact (moment_sum ht j j).hasSum
  have hh : HasSum (radial t) (∑ _ : Fin 4, ∑' k, moment t i i k) := by
    refine (hasSum_sum (s := Finset.univ) (fun j _ => h j)).congr_fun fun k => ?_
    simp only [radial,frequency,moment,periodicFrequency,sq,Finset.mul_sum,Finset.sum_mul]
  have hr : radialSum t = 4*(∑' k, moment t i i k) := by
    simpa [radialSum] using hh.tsum_eq
  rw [hr]
  ring

end Critical.LinearFlow.Meter.Trace
