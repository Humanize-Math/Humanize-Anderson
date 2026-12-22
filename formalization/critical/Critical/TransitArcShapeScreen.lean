import Critical.TransitArcShapeMatrix
import Critical.TransitArcShellSmooth

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShapeScreenSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

theorem slopeAt_shape (t : ℝ) (a L : Coordinates.Kinetic) :
    slopeAt t a L = Shape.value (G (0,0,L)) (G (0,0,a)) t := by
  funext j
  have he := symbol_add 0 L 1 j
  rw [zero_add,one_smul,one_mul] at he
  have he' : G (0,0,0) = 1 := by ext; simp [G]
  rw [slopeAt,Shape.corr_eq,Shape.value,← he']
  change _ = (refSymbol L j-refSymbol 0 j)*Shape.first t (refSymbol a j)
  rw [he,add_sub_cancel_left]

theorem screenJet_smooth (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (L : Coordinates.Kinetic)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    SmoothAt (Trajectory.FirstContact.Outer.Modulation.shift k) (screenJet t a L) (Real.sqrt t) (14000000*‖L‖/t) := by
  have hh (j : I) := Shape.changes (norm_nonneg L)
    (cube (0,0,L) (show ‖kinetic (0,0,L)‖ ≤ ‖L‖ from le_rfl)) (cube (0,0,a) ha) ht j k hk
  have hf : Translated (screenJet t a L) 0 (slopeAt t a L) := by
    intro u j
    rw [zero_add,screenJet,harmonics_repr (slopeAt_sum ht ha L)]
  have hn := norm_nonneg L
  constructor
  · apply hf.norm (by positivity)
    intro j
    have hu : cap t j ≤ 16/t := mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [ht]) (massiveFrequency_pos zero_lt_one j).le))
    refine (slopeAt_bound ht ha L j).trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hn]) ht.le
  · apply (hf.next k).norm (by positivity)
    intro j
    rw [slopeAt_shape]
    refine (hh j).1.trans ?_
    have hw := Real.sqrt_pos.mpr ht
    rw [div_le_iff₀ hw,mul_right_comm (Real.sqrt t),← sq,Real.sq_sqrt ht.le,mul_div_cancel₀ _ ht.ne']
    linarith only [hn]
  · apply (hf.twice k).norm (by positivity)
    intro j
    have he := (hh (k+j)).2
    rw [show k+j-k=j by abel] at he
    rw [slopeAt_shape,Real.sq_sqrt ht.le,mul_div_cancel₀ _ ht.ne',
      show ∀ x y z : ℝ, x-y-(y-z) = x-2*y+z by intros;ring]
    exact he

theorem connector_smooth (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    SmoothAt (Trajectory.FirstContact.Outer.Modulation.shift k) (connector t a s) (Real.sqrt t) (14000000*‖a‖/t) := by
  simpa only [norm_neg] using screenJet_smooth ht (line_norm ha hs) (-a) hk

end Critical.LinearFlow.Meter
