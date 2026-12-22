import PaperAlignment.LinearTable
import Critical.FastEnvelope

/-! The reference parameter moves from a to m, with physical mark still based at a.
The slope of the regularising symbol now uses both endpoint matrices. -/
noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

open Trajectory.Body
local instance commonSegmentSymbolOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a m : Coordinates.Kinetic} {s t : ℝ}

def segmentVelocity (t : ℝ) (a m : Coordinates.Kinetic) (s : ℝ) (k : I) :=
  corrSlope t (refSymbol (segmentAt a m s) k) (metricSymbol (-(a-m)) k)

@[simp] theorem segmentAt_zero (a m : Coordinates.Kinetic) : segmentAt a m 0 = a := by
  simp [segmentAt]

@[simp] theorem segmentAt_one (a m : Coordinates.Kinetic) : segmentAt a m 1 = m := by
  simp [segmentAt]

theorem segment_affine (a m : Coordinates.Kinetic) (s : ℝ) (k : I) :
    refSymbol (segmentAt a m s) k = refSymbol a k + s*metricSymbol (-(a-m)) k := by
  simp only [refSymbol,Modes.matrixSymbol,Modes.matrixForm,G,Matrix.of_apply,segmentAt,Pi.smul_apply,
    Pi.add_apply,Pi.sub_apply,
    smul_eq_mul,metricSymbol,Pi.neg_apply,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem segment_symbol_deriv (a m : Coordinates.Kinetic) (s : ℝ) (k : I) :
    HasDerivAt (fun u => refSymbol (segmentAt a m u) k) (metricSymbol (-(a-m)) k) s := by
  simp_rw [segment_affine]
  simpa only [one_mul] using (((hasDerivAt_id' s).mul_const (metricSymbol (-(a-m)) k)).const_add
    (refSymbol a k))

theorem segment_norm (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖segmentAt a m s‖ ≤ 1/8 := by
  rw [show segmentAt a m s = (1-s) • a + s • m by unfold segmentAt; module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.1,Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left hm hs.1)).trans_eq (by ring)

theorem segment_symbol_dir (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    |metricSymbol (-(a-m)) k| ≤ 2 * refSymbol (segmentAt a m s) k := by
  have he := segment_affine a m 1 k
  rw [segmentAt_one,one_mul] at he
  have hb := (cube (0,0,a) ha).bound (by norm_num) k
  have hc := (cube (0,0,m) hm).bound (by norm_num) k
  have hu := refSymbol_low (segment_norm ha hm hs) k
  change |refSymbol a k - massiveFrequency 1 k| ≤ _ at hb
  change |refSymbol m k - massiveFrequency 1 k| ≤ _ at hc
  rw [abs_le] at hb hc ⊢
  constructor <;> linarith only [he,hb,hc,hu,show massiveFrequency 1 k = 1+frequency k from rfl]

theorem segment_shift_deriv (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    HasDerivAt (fun u => refShift t (segmentAt a m u) k) (segmentVelocity t a m s k) s :=
  corrSlope_deriv ht (refSymbol_pos (segment_norm ha hm hs) k) (segment_symbol_deriv _ _ _ _)

theorem segment_sum_deriv (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    HasDerivAt (fun u => refSum t (segmentAt a m u) k) (metricSymbol (-(a-m)) k + segmentVelocity t a m s k) s :=
  (segment_symbol_deriv _ _ _ _).add (segment_shift_deriv ht ha hm hs k)

theorem segment_velocity_bound (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8)
    (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    |segmentVelocity t a m s k| ≤ 2 * cap t k := by
  have hx := refSymbol_pos (segment_norm ha hm hs) k
  have hp : |metricSymbol (-(a-m)) k / 2| ≤ refSymbol (segmentAt a m s) k := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [segment_symbol_dir ha hm hs k]
  have hb := (corrSlope_le ht hx hp).trans (corrCost ht hx (refSymbol_low (segment_norm ha hm hs) k))
  rw [show segmentVelocity t a m s k =
      2 * corrSlope t (refSymbol (segmentAt a m s) k) (metricSymbol (-(a-m)) k / 2)
      by unfold segmentVelocity corrSlope; ring, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hb zero_le_two

end Critical.LinearFlow.Meter
