import PaperAlignment.CommonSegmentSymbol

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentScreenOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a m : Coordinates.Kinetic} {s t : ℝ}

def segmentConnector (t : ℝ) (a m : Coordinates.Kinetic) (s : ℝ) : Op :=
  harmonics (segmentVelocity t a m s)

theorem segment_velocity_sum (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) :
    Summable (segmentVelocity t a m s) :=
  Summable.of_norm_bounded _ ((cap_sum ht).mul_left 2) fun k =>
    (Real.norm_eq_abs _).trans_le (segment_velocity_bound ht ha hm hs k)

theorem segment_connector_symmetric (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) :
    Symmetric (segmentConnector t a m s) :=
  harmonics_symm (segment_velocity_sum ht ha hm hs)

theorem segment_connector_mode (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    segmentConnector t a m s (torusOperatorMode 1 k) =
      (segmentVelocity t a m s k:ℂ) • torusOperatorMode 1 k :=
  harmonics_mode (segment_velocity_sum ht ha hm hs) k

theorem segment_screen_deriv (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => screen t (segmentAt a m u)) (segmentConnector t a m s) s :=
  harmonics_deriv (f := fun u => refShift t (segmentAt a m u)) (g := segmentVelocity t a m) hs
    ((cap_sum ht).mul_left 2) (shift_sum ht (segment_norm ha hm (Ioo_subset_Icc_self hs)))
    (fun _ hu => segment_shift_deriv ht ha hm (Ioo_subset_Icc_self hu))
    (fun _ hu => segment_velocity_bound ht ha hm (Ioo_subset_Icc_self hu))

theorem segment_screen_cont (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) :
    ContinuousOn (fun u => screen t (segmentAt a m u)) (Icc 0 1) :=
  harmonics_cont (f := fun u => refShift t (segmentAt a m u)) (cap_sum ht)
    (fun k _ hs => (segment_shift_deriv ht ha hm hs k).continuousAt.continuousWithinAt)
    (fun _ hs => shift_bound ht (segment_norm ha hm hs))

theorem segment_connector_cont (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) :
    ContinuousOn (segmentConnector t a m) (Icc 0 1) := by
  refine harmonics_cont (f := segmentVelocity t a m) ((cap_sum ht).mul_left 2) ?_
    (fun _ hs => segment_velocity_bound ht ha hm hs)
  intro k s hs
  have hf := (segment_symbol_deriv a m s k).continuousAt
  have hg := (segment_shift_deriv ht ha hm hs k).continuousAt
  have he := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht
    (refSymbol_pos (segment_norm ha hm hs) k)))).ne'
  exact (continuousAt_const.mul ((continuousAt_const.sub
    (continuousAt_const.mul hf)).sub (continuousAt_const.mul hg)) |>.div
    ((continuousAt_const.mul hf).rexp.sub continuousAt_const) he).continuousWithinAt

end Critical.LinearFlow.Meter
