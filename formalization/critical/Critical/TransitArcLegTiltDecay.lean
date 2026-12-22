import Critical.TransitArcLegTiltWave

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {s t x q h : ℝ}

open Trajectory.Body
local instance arcLegTiltDecayOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic}


open Shield.Alarm.Mass Trace Decay.MatrixLine.Tilt
variable {u w : ℝ}



theorem tilt_step_decay {d γ B : ℝ} {a b c : ℂ}
    (hw : 0 < w)
    (hu : u = Real.exp (-(γ/3)*d)/8) (hh : h = u^2)
    (ha : ‖a‖ ≤ B/w^6*Real.exp (-γ*d)) (hb : ‖b‖ ≤ B/w^6*Real.exp (-γ*d))
    (hc : ‖((h⁻¹:ℝ):ℂ) * (a-b) - c‖ ≤ tiltPrice/(w^2)^3*u) :
    ‖c‖ ≤ (128*B + tiltPrice/8)/w^6 * Real.exp (-(γ/3)*d) := by
  have hp : 0 < u := by rw [hu]; positivity
  have he : Real.exp (-γ*d) = (8*u)^3 := by
    rw [show 8*u = Real.exp (-(γ/3)*d) by rw [hu]; ring,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hx : Real.exp (-(γ/3)*d) = 8*u := by rw [hu]; ring
  let v := ((h⁻¹:ℝ):ℂ) * (a-b)
  have hv : ‖v‖ ≤ h⁻¹*(B/w^6*Real.exp (-γ*d) + B/w^6*Real.exp (-γ*d)) := by
    have hh' : 0 < h := by rw [hh]; positivity
    unfold v
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ha hb)) (by positivity)
  have hz : ‖c‖ ≤ ‖v‖ + ‖v-c‖ := by
    rw [norm_sub_rev]
    simpa only [sub_zero,add_comm] using (norm_sub_le_norm_sub_add_norm_sub c v 0)
  refine hz.trans ((add_le_add hv hc).trans_eq ?_)
  rw [he,hx,hh]
  field_simp
  ring

theorem strip_decay_unit :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {a L : Coordinates.Kinetic}, ‖a‖ ≤ 1/32 → ‖L‖ ≤ 1 →
        ∀ x y : UnitTorus, ‖legWaves (stripSymbol flatLeg (w^2) a L) (x-y)‖ ≤
          B/w^6*Real.exp (-γ*(dist x y/w)) := by
  obtain ⟨B,γ,hb,hg,H⟩ := stripValue_decay
  have ht := tiltPrice_pos
  refine ⟨128*B+tiltPrice/8,γ/3,by positivity,by positivity,?_⟩
  intro w hw hw' hπ a L ha hl x y
  let d := dist x y/w
  have hd : 0 ≤ d := by unfold d; positivity
  let u := Real.exp (-(γ/3)*d)/8
  let h := u^2
  have hu : 0 < u := by unfold u; positivity
  have hl' : u ≤ 1/8 := div_le_div_of_nonneg_right
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hg]) hd))
    (by norm_num)
  have hh : h ≤ 1/32 := (pow_le_pow_left₀ hu.le hl' 2).trans (by norm_num)
  have hp : 0 < h := sq_pos_of_pos hu
  have h₀ : ‖a‖ ≤ 1/8 := ha.trans (by norm_num)
  have h₁ := arc_line_size ha hl ⟨hp.le,hh⟩
  have ht' := sq_pos_of_pos hw
  have he := (stripError_series ht' (pow_le_one₀ hw.le hw') ha hl hp hh rfl hu.le).2 (x-y)
  rw [legWaves_step ht' h₀ h₁] at he
  exact tilt_step_decay hw (d:=d) (γ:=γ) rfl rfl (H hw hw' hπ h₁ x y) (H hw hw' hπ h₀ x y) he

end Critical.LinearFlow.Meter
