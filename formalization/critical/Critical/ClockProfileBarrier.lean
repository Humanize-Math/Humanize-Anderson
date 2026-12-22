import Critical.ClockProfileBackwardBounds

/-! Backward integration on one closed arc by a weighted squared barrier. -/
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


variable {c : ℝ}



def slope (ω l u t : ℝ) :=
  -(ω^2)*Real.exp (-ω*(t-l)) + ω^2*Real.exp (-ω*(u-t))

theorem envelope_calc (hw : 0 < ω) (hu : ω ≤ 1) (hc : 0 < c) (l u t : ℝ) :
    HasDerivAt (envelope c ω l u) (slope ω l u t) t ∧
    slope ω l u t ≤ envelope c ω l u t := by
  constructor
  · have hh := ((((hasDerivAt_id' t).sub_const l).const_mul (-ω)).exp.const_mul ω).const_add
      (1/c^23)
    have hh' := (((hasDerivAt_id' t).const_sub u).const_mul (-ω)).exp.const_mul ω
    convert hh.add hh' using 1
    unfold slope
    ring
  · have he := mul_le_mul_of_nonneg_right (pow_le_of_le_one hw.le hu
      (by decide : (2:ℕ) ≠ 0)) (Real.exp_pos (-ω*(u-t))).le
    unfold slope envelope
    linarith only [he,show 0 ≤ ω^2*Real.exp (-ω*(t-l)) by positivity,
      show 0 ≤ ω*Real.exp (-ω*(t-l)) by positivity,show 0 ≤ 1/c^23 by positivity]

theorem barrier_deriv {x f h k V : ℝ} (hv : 3/2 ≤ V)
    (hf : |f| ≤ h/4) (hk : k ≤ h) :
    5/2*(x^2-h^2) ≤ 2*x*(V*x+f) - 2*h*k := by
  have hh : 0 ≤ h := by linarith only [hf,abs_nonneg f]
  have hf' := pow_le_pow_left₀ (abs_nonneg _) hf 2
  rw [sq_abs] at hf'
  linarith only [hf',sq_nonneg (x+2*f),mul_le_mul_of_nonneg_right hv (sq_nonneg x),
    mul_le_mul_of_nonneg_left hk hh,sq_nonneg h]

theorem terminal_barrier {F H : ℝ → ℝ} (ha : a ≤ d)
    (hf : ContinuousOn F (Icc a d)) (hh : ContinuousOn H (Icc a d))
    (hd : ∀ t ∈ Ioo a d, ∃ V f k : ℝ, HasDerivAt F (V*F t+f) t ∧ HasDerivAt H k t ∧
      3/2 ≤ V ∧ |f| ≤ H t / 4 ∧ k ≤ H t)
    (hn : ∀ t, 0 ≤ H t) (hT : |F d| ≤ H d) :
    ∀ t ∈ Icc a d, |F t| ≤ H t := by
  let g (t : ℝ) := Real.exp (-(5/2)*t) * (F t^2-H t^2)
  have he (t : ℝ) (ht : t ∈ interior (Icc a d)) : ∃ w, HasDerivAt g w t ∧ 0 ≤ w := by
    rw [interior_Icc] at ht
    obtain ⟨V,f,k,hv,hk,h₁,h₂,h₃⟩ := hd t ht
    refine ⟨_,(((hasDerivAt_id' t).const_mul (-(5/2):ℝ)).exp.mul
      ((hv.pow 2).sub (hk.pow 2))),?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_left
      (barrier_deriv (x:=F t) h₁ h₂ h₃) (Real.exp_pos (-(5/2*t))).le]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a d)
    (show ContinuousOn g (Icc a d) by unfold g; fun_prop)
    (fun t ht => (he t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (he t ht).choose_spec.1.deriv.symm ▸ (he t ht).choose_spec.2)
  intro x hx
  have hw := hmono hx (right_mem_Icc.mpr ha) hx.2
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hT 2
  rw [sq_abs] at hd'
  have hu : F x^2-H x^2 ≤ 0 := nonpos_of_mul_nonpos_right
    (hw.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hd')))
    (Real.exp_pos _)
  exact (sq_le_sq.mp (sub_nonpos.mp hu)).trans_eq (abs_of_nonneg (hn x))

end Backward
end Critical.TwoLoop.Physical
