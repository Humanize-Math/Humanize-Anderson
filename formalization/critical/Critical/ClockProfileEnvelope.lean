import Critical.ClockProfileSource

/-! Two-sided heat envelope for the backward scalar equation. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}



namespace Backward


variable {S b q J₀ U₀ E : ℝ}


variable {ε R v₀ H : ℝ}


def envelope (c ω l u t : ℝ) :=
  1/c^23 + ω*Real.exp (-ω*(t-l)) + ω*Real.exp (-ω*(u-t))

variable {c : ℝ}

theorem floor (hw : 0 < ω) :
    1/c^23 ≤ envelope c ω l u t := by
  unfold envelope
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem covered (hc : 1 ≤ c) (hb : 0 < b) (hi : 1/b ≤ c^18) :
    envelope c ω l u t ≤ Profile.price b ω l u t := by
  have hp := zero_lt_one.trans_le hc
  have h₀ : 1/c^18 ≤ b := by
    rw [div_le_iff₀ (by positivity : 0 < c^18),mul_comm]
    exact (div_le_iff₀ hb).mp hi
  unfold envelope Profile.price
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h₀ (by norm_num : (0:ℝ) ≤ 5/4))
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)

theorem under (hc : 1 ≤ c) (hb : 0 < b) (hb' : b ≤ 1/c^14) :
    Profile.price b ω l u t ≤ 1/c^12 + envelope c ω l u t := by
  have hp := zero_lt_one.trans_le hc
  have h₀ : 1/c^14 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hc)
  have he := (Real.rpow_le_rpow_of_exponent_ge hb (hb'.trans h₀)
    (by norm_num : (1:ℝ) ≤ 5/4)).trans_eq (Real.rpow_one _)
  have h₁ := hb'.trans (one_div_le_one_div_of_le (by positivity : 0 < c^12)
    (pow_le_pow_right₀ hc (by decide)))
  unfold Profile.price envelope
  linarith only [he,h₁,show 0 ≤ 1/c^23 by positivity]

theorem absorb (hc : 1000000 ≤ c) (hC : 256 ≤ C) (h : 1/c^23 ≤ H)
    (he : E ≤ 1/c^12 + H) :
    C/16*H+1000000*(1/c^13)*(1/c^12)+9*(1/c^13)*(C*E) ≤ C/8*H := by
  have h₀ : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le h₀
  have hu : 1 ≤ C := by linarith only [hC]
  have hC' := zero_lt_one.trans_le hu
  have hH := (show 0 < 1/c^23 by positivity).trans_le h
  have h₁ : 1000000*(1/c^13)*(1/c^12) ≤ H := by
    refine le_trans ?_ h
    rw [show 1000000*(1/c^13)*(1/c^12) = (1000000/c^2)/c^23 by field_simp; ring]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
      (hc.trans (le_self_pow₀ h₀ (by decide)))) (by positivity)
  have h₂ : 9*(1/c^13)*(1/c^12) ≤ H/64 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right h (by norm_num))
    rw [show 9*(1/c^13)*(1/c^12) = (9/c^2)/c^23 by field_simp; ring,
      div_right_comm (1:ℝ) (c^23) 64]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 64)]
    linarith only [hc,le_self_pow₀ h₀ (by decide : (2:ℕ) ≠ 0)]
  have h₃ : 9*(1/c^13) ≤ 1/64 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 64)]
    linarith only [hc,le_self_pow₀ h₀ (by decide : (13:ℕ) ≠ 0)]
  have h₄ := mul_le_mul_of_nonneg_left he (show 0 ≤ 9*(1/c^13)*C by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h₂ hC'.le
  have h₆ := mul_le_mul_of_nonneg_right h₃ (mul_pos hC' hH).le
  simp only [one_div] at h₁ h₄ h₅ h₆ ⊢
  norm_num at h₆
  linarith only [h₁,h₄,hH,mul_le_mul_of_nonneg_right hC hH.le,h₅,h₆]

end Backward
end Critical.TwoLoop.Physical
