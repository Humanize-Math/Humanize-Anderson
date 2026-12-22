import Critical.TransitArcCellRemainder
import Critical.TransitArcCellInverse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {s t x q h : ℝ}

open Trajectory.Body
local instance arcCellMultiplierOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic}

local notation "Op" => UnitTorusOperator

def screenStep (t : ℝ) (a L : Coordinates.Kinetic) (h : ℝ) : Op :=
  ((h⁻¹:ℝ):ℂ) • (screen t (a + h • L) - screen t a)

theorem screenStep_error (ht : 0 < t) (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (hh : 0 < h) (hu : h ≤ 1/32) :
    ‖screenStep t a L h - screenJet t a L‖ ≤ 4096/t*h := by
  let ψ := fun k : I => h⁻¹*(refShift t (a + h • L) k - refShift t a k) - slopeAt t a L k
  have hb (k : I) : ‖(ψ k:ℂ)‖ ≤ 4096/t*h := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact arc_shift_remainder ht ha hl hh hu k
  have hd := torusFourierMultiplier_norm_le (L := 1) _ (by positivity) hb
  have h₀ : ‖a‖ ≤ 1/8 := ha.trans (by norm_num)
  have h₁ := arc_line_size ha hl ⟨hh.le,hu⟩
  refine le_trans (le_of_eq (congrArg norm ?_)) hd
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [screenStep,screenJet,screen,screen,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,
    Pi.sub_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,map_sub,lp.coeFn_sub,
    Pi.sub_apply,harmonics_repr (shift_sum ht h₁),harmonics_repr (shift_sum ht h₀),
    harmonics_repr (slopeAt_sum ht h₀ _),torusFourierMultiplier_repr]
  simp only [ψ,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,mul_assoc]

theorem screenStep_bound (ht : 0 < t) (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (hh : 0 < h) (hu : h ≤ 1/32) :
    ‖screenStep t a L h‖ ≤ 256/t := by
  have hc := norm_sub_le_norm_sub_add_norm_sub (screenStep t a L h) (screenJet t a L) 0
  rw [sub_zero,sub_zero] at hc
  refine hc.trans
    ((add_le_add (screenStep_error ht ha hl hh hu)
      (jet_link ht (ha.trans (by norm_num)) L)).trans ?_)
  rw [div_mul_eq_mul_div,← add_div,div_le_div_iff_of_pos_right ht]
  linarith only [hu,hl]

end Critical.LinearFlow.Meter
