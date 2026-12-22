import Critical.TransitArcLegTiltDecay

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {s t x q h : ℝ}

open Trajectory.Body
local instance arcMeanBarrierOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic}


open Shield.Alarm.Mass Trace Decay.MatrixLine.Tilt
variable {u w : ℝ}




theorem stripValue_step_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {a b : Coordinates.Kinetic}, ‖a‖ ≤ 1/32 → ‖b‖ ≤ 1/32 → ‖b-a‖ ≤ 1/32 →
        ∀ x y : UnitTorus, ‖legWaves (stripValue (w^2) b) (x-y) -
          legWaves (stripValue (w^2) a) (x-y)‖ ≤ (tiltPrice+B)/w^6*‖b-a‖ := by
  obtain ⟨B,γ,hb,hg,H⟩ := strip_decay_unit
  refine ⟨B,hb,?_⟩
  intro w hw hu hπ a b ha hb' hh x y
  by_cases h : b-a = 0
  · rw [sub_eq_zero.mp h]
    simp
  have hp := norm_pos_iff.mpr h
  let L := ‖b-a‖⁻¹ • (b-a)
  have he : a+‖b-a‖ • L = b := by
    rw [show ‖b-a‖ • L = b-a from smul_inv_smul₀ hp.ne' _, add_comm, sub_add_cancel]
  have hl : ‖L‖ ≤ 1 := by
    unfold L
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have ht := sq_pos_of_pos hw
  have he' := (stripError_series ht (pow_le_one₀ hw.le hu) ha hl hp hh
    (Real.sq_sqrt hp.le) (Real.sqrt_nonneg _)).2 (x-y)
  rw [legWaves_step ht (ha.trans (by norm_num)) (by rw [he]; exact hb'.trans (by norm_num)),he] at he'
  have h₁ := H hw hu hπ ha hl x y
  have h₂ : Real.exp (-γ*(dist x y/w)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (by positivity))
  have hd := norm_sub_le_norm_sub_add_norm_sub
    (((‖b-a‖⁻¹:ℝ):ℂ) * (legWaves (stripValue (w^2) b) (x-y) -
      legWaves (stripValue (w^2) a) (x-y))) (legWaves (stripSymbol flatLeg (w^2) a L) (x-y)) 0
  rw [sub_zero,sub_zero] at hd
  have h₄ := hd.trans (add_le_add he' h₁)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp] at h₄
  have h₅ := tiltPrice_pos
  have h₆ := Real.sqrt_le_one.mpr (hh.trans (by norm_num))
  exact h₄.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_right (by positivity) h₆) (mul_le_of_le_one_right (by positivity) h₂)) hp.le).trans_eq
    (by ring))

end Critical.LinearFlow.Meter
