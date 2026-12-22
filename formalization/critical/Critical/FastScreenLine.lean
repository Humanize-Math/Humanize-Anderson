import Critical.FastScreenSymbol
import Critical.FastTone

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastScreenLineOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a : Coordinates.Kinetic} {s t : ℝ}

def screen (t : ℝ) (x : Coordinates.Kinetic) : Op := harmonics (refShift t x)
def connector (t : ℝ) (a : Coordinates.Kinetic) (s : ℝ) : Op :=
  harmonics (refVelocity t a s)

theorem shift_sum (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) : Summable (refShift t a) :=
  Summable.of_norm_bounded _ (cap_sum ht) fun k =>
    (Real.norm_eq_abs _).trans_le (shift_bound ht ha k)

theorem velocity_sum (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) :
    Summable (refVelocity t a s) :=
  Summable.of_norm_bounded _ (cap_sum ht) fun k =>
    (Real.norm_eq_abs _).trans_le (velocity_bound ht ha hs k)

theorem screen_eq (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) :
    screen t a = Screen.corr
      (Modes.matrixHeat _ (Trajectory.Body.cube (0,0,a) ha)) t := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [screen,harmonics_repr (shift_sum ht ha),Screen.corr_repr _ ht]
  rfl

theorem screen_symmetric (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) : Symmetric (screen t a) :=
  harmonics_symm (shift_sum ht ha)

theorem connector_symmetric (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) :
    Symmetric (connector t a s) :=
  harmonics_symm (velocity_sum ht ha hs)

theorem connector_mode (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    connector t a s (torusOperatorMode 1 k) =
      (refVelocity t a s k:ℂ) • torusOperatorMode 1 k :=
  harmonics_mode (velocity_sum ht ha hs) k

theorem screen_deriv (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => screen t (line a u)) (connector t a s) s :=
  harmonics_deriv (f := fun u => refShift t (line a u)) (g := refVelocity t a) hs
    (cap_sum ht) (shift_sum ht (line_norm ha (Ioo_subset_Icc_self hs)))
    (fun _ hu => refShift_deriv ht ha (Ioo_subset_Icc_self hu))
    (fun _ hu => velocity_bound ht ha (Ioo_subset_Icc_self hu))

theorem green_scalar (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (k : I) :
    (refSum t a k)⁻¹ = cutoffGreenSymbol t (refSymbol a k) := by
  exact inv_eq_of_mul_eq_one_left (cutoffGreenSymbol_mul_regularized ht (refSymbol_pos ha k))

theorem harmonics_cont {f : ℝ → I → ℝ} {M : I → ℝ}
    (hm : Summable M) (h : ∀ k, ContinuousOn (fun s => f s k) (Icc 0 1))
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, |f s k| ≤ M k) :
    ContinuousOn (fun u => harmonics (f u)) (Icc 0 1) := by
  refine continuousOn_tsum (f := fun k u => f u k • tone k)
    (fun k => (h k).smul continuousOn_const) hm ?_
  intro k s hs
  change ‖f s k • tone k‖ ≤ M k
  refine (norm_smul_le (f s k) (tone k)).trans ?_
  rw [Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (tone_norm _)).trans (hb s hs k)

theorem screen_cont (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) :
    ContinuousOn (fun u => screen t (line a u)) (Icc 0 1) :=
  harmonics_cont (f := fun u => refShift t (line a u)) (cap_sum ht)
    (fun k _ hs => (refShift_deriv ht ha hs k).continuousAt.continuousWithinAt)
    (fun _ hs => shift_bound ht (line_norm ha hs))

theorem connector_cont (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) :
    ContinuousOn (connector t a) (Icc 0 1) := by
  refine harmonics_cont (f := refVelocity t a) (cap_sum ht) ?_
    (fun _ hs => velocity_bound ht ha hs)
  intro k s hs
  have hf := (refSymbol_deriv a s k).continuousAt
  have hg := (refShift_deriv ht ha hs k).continuousAt
  have he := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht
    (refSymbol_pos (line_norm ha hs) k)))).ne'
  exact (continuousAt_const.mul ((continuousAt_const.sub
    (continuousAt_const.mul hf)).sub (continuousAt_const.mul hg)) |>.div
    ((continuousAt_const.mul hf).rexp.sub continuousAt_const) he).continuousWithinAt

end Critical.LinearFlow.Meter

