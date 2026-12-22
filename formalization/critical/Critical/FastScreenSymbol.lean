import Critical.FastSlope

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

open Trajectory.Body
local instance fastScreenOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a : Coordinates.Kinetic} {s t : ℝ}

def refSymbol (x : Coordinates.Kinetic) := Modes.matrixSymbol (G (0,0,x))

def refShift (t : ℝ) (x : Coordinates.Kinetic) (k : I) := correctionSymbol t (refSymbol x k)

def refVelocity (t : ℝ) (a : Coordinates.Kinetic) (s : ℝ) (k : I) :=
  corrSlope t (refSymbol (line a s) k) (metricSymbol (-a) k)

def refSum (t : ℝ) (x : Coordinates.Kinetic) (k : I) := refSymbol x k + refShift t x k

theorem refSymbol_line (a : Coordinates.Kinetic) (s : ℝ) (k : I) :
    refSymbol (line a s) k = refSymbol a k + s*metricSymbol (-a) k := by
  simp only [refSymbol,Modes.matrixSymbol,Modes.matrixForm,G,Matrix.of_apply,line,Pi.smul_apply,
    smul_eq_mul,metricSymbol,Pi.neg_apply,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem refSymbol_deriv (a : Coordinates.Kinetic) (s : ℝ) (k : I) :
    HasDerivAt (fun u => refSymbol (line a u) k) (metricSymbol (-a) k) s := by
  simp_rw [refSymbol_line]
  simpa only [one_mul] using (((hasDerivAt_id' s).mul_const (metricSymbol (-a) k)).const_add
    (refSymbol a k))

theorem line_norm (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) : ‖line a s‖ ≤ 1/8 := by
  rw [line,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1)).trans ha

theorem refSymbol_low (ha : ‖a‖ ≤ 1/8) (k : I) :
    massiveFrequency 1 k / 2 ≤ refSymbol a k :=
  (div_le_iff₀ zero_lt_two).mpr (((Modes.matrixHeat _ (cube (0,0,a) ha)).lower k).trans_eq (mul_comm _ _))

theorem refSymbol_pos (ha : ‖a‖ ≤ 1/8) (k : I) : 0 < refSymbol a k :=
  (half_pos (massiveFrequency_pos zero_lt_one k)).trans_le (refSymbol_low ha k)

theorem refSum_pos (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (k : I) : 0 < refSum t a k :=
  add_pos (refSymbol_pos ha k) (correctionSymbol_pos ht (refSymbol_pos ha k))

theorem refSymbol_dir (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    |metricSymbol (-a) k| ≤ refSymbol (line a s) k := by
  have he : metricSymbol (-a) k = massiveFrequency 1 k - refSymbol a k := by
    have hh := refSymbol_line a 1 k
    simp only [line,sub_self,zero_smul,one_mul] at hh
    rw [show refSymbol 0 k = massiveFrequency 1 k by
      rw [refSymbol,show G (0,0,0) = 1 by ext; simp [G],Modes.matrixSymbol_one]] at hh
    linarith only [hh]
  rw [he,abs_sub_comm]
  have hb := (cube (0,0,a) ha).bound (by norm_num) k
  have hu := refSymbol_low (line_norm ha hs) k
  change |refSymbol a k - massiveFrequency 1 k| ≤ _ at hb
  linarith only [hb,hu,show massiveFrequency 1 k = 1+frequency k from rfl]

theorem refShift_deriv (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    HasDerivAt (fun u => refShift t (line a u) k) (refVelocity t a s k) s :=
  corrSlope_deriv ht (refSymbol_pos (line_norm ha hs) k) (refSymbol_deriv _ _ _)

theorem refSum_deriv (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    HasDerivAt (fun u => refSum t (line a u) k) (metricSymbol (-a) k + refVelocity t a s k) s :=
  (refSymbol_deriv _ _ _).add (refShift_deriv ht ha hs k)

def cap (t : ℝ) (k : I) := 16/t * freeHeatSymbol (t/4) (massiveFrequency 1 k)

theorem cap_sum (ht : 0 < t) : Summable (cap t) :=
  (Shield.Alarm.Mass.heat_sum (by positivity : 0 < t/4) 1).mul_left _

theorem shift_bound (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (k : I) : |refShift t a k| ≤ cap t k := by
  have hx := refSymbol_pos ha k
  have hp := correctionSymbol_pos ht hx
  rw [refShift,abs_of_pos hp]
  exact (le_mul_of_one_le_right hp.le
    (by linarith only [mul_pos ht hx])).trans (corrCost ht hx (refSymbol_low ha k))

theorem velocity_bound (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    |refVelocity t a s k| ≤ cap t k :=
  (corrSlope_le ht (refSymbol_pos (line_norm ha hs) k) (refSymbol_dir ha hs k)).trans
    (corrCost ht (refSymbol_pos (line_norm ha hs) k) (refSymbol_low (line_norm ha hs) k))

end Critical.LinearFlow.Meter

