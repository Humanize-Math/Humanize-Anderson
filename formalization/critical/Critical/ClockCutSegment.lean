import Critical.ClockCutEnds

/-! Integration along frozen-mask arcs with the external frequency weights held at their final value. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}





namespace FourPoint
open Quadrature


variable {G : KineticMatrix}


open Shield.Alarm.Mass.Force.Mean PairPath

open Triple Twist
variable {z : Record.Box} {t : ℝ}








def envelope (A B o t : ℝ) :=
  (A+B*Real.exp (-(t-o)))*radiusTime t^2

private theorem enveloped (A B o t : ℝ) :
    HasDerivAt (envelope A B o) ((4*A+3*B*Real.exp (-(t-o)))*radiusTime t^2) t := by
  have he := ((hasDerivAt_id' t).sub_const o).neg.exp
  refine ((((he.const_mul B).const_add A).mul ((Mass.radius_deriv t).pow 2))).congr_deriv ?_
  ring

theorem envelope_mono {A B C D : ℝ} (ha : A ≤ C) (hb : B ≤ D) (o t : ℝ) :
    envelope A B o t ≤ envelope C D o t :=
  mul_le_mul_of_nonneg_right (add_le_add ha (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le))
    (sq_nonneg _)

private theorem diff_lower {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d e, HasDerivAt f d t ∧ HasDerivAt g e t ∧ d ≤ e) :
    f b-f a ≤ g b-g a := by
  have hh := monotoneOn_of_deriv_nonneg (convex_Icc a b) (hg.sub hf)
    (by
      intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d,e,h₁,h₂,_⟩ := hd t ht
      exact (h₂.sub h₁).differentiableAt.differentiableWithinAt)
    (by
      intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d,e,h₁,h₂,h₃⟩ := hd t ht
      rw [(h₂.sub h₁).deriv]
      exact sub_nonneg.mpr h₃)
  have he := hh (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [Pi.sub_apply] at he
  linarith only [he]


theorem price_segment {A B o s t : ℝ} {k l : Grid 4} {f : ℝ → ℝ}
    (hG : matrixCube G (1/8)) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : s ≤ t) (hc : ContinuousOn f (Icc s t))
    (hi : gate G s k l * |f s| ≤ envelope A B o s)
    (hd : ∀ u ∈ Ioo s t, ∃ d, HasDerivAt f d u ∧ gate G u k l * |d| ≤ envelope A B o u) :
    gate G t k l * |f t| ≤ envelope A B o t := by
  let W := gate G t k l
  let F (u) := W*f u
  have hw : 0 < W := gate_pos _ _ _ _
  have h₀ : |F s| ≤ envelope A B o s := by
    rw [show F s = W*f s from rfl,abs_mul,abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_right (gate_anti hG hs _ _) (abs_nonneg _)).trans hi
  have hh (u) (hu : u ∈ Ioo s t) : ∃ d e, HasDerivAt F d u ∧
      HasDerivAt (envelope A B o) e u ∧ |d| ≤ e := by
    obtain ⟨d,h₁,h₂⟩ := hd u hu
    refine ⟨_,_,h₁.const_mul W,enveloped _ _ _ _,?_⟩
    rw [abs_mul,abs_of_pos hw]
    refine ((mul_le_mul_of_nonneg_right (gate_anti hG hu.2.le k l) (abs_nonneg _)).trans h₂).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [ha,mul_nonneg hb (Real.exp_pos (-(u-o))).le]) (sq_nonneg _)
  have he : ContinuousOn (envelope A B o) (Icc s t) :=
    fun u _ => (enveloped A B o u).continuousAt.continuousWithinAt
  have hf : ContinuousOn F (Icc s t) := continuousOn_const.mul hc
  have hp := diff_lower hs hf he (fun u hu => by
    obtain ⟨d,e,h₁,h₂,h₃⟩ := hh u hu
    exact ⟨_,_,h₁,h₂,(le_abs_self d).trans h₃⟩)
  have hn := diff_lower hs hf.neg he (fun u hu => by
    obtain ⟨d,e,h₁,h₂,h₃⟩ := hh u hu
    exact ⟨_,_,h₁.neg,h₂,(neg_le_abs d).trans h₃⟩)
  simp only [Pi.neg_apply] at hn
  change W * |f t| ≤ _
  rw [← abs_of_pos hw,← abs_mul]
  change |F t| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [hp,hn,abs_le.mp h₀]

end FourPoint
end Critical.TwoLoop.Physical.Character

