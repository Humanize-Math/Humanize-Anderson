import Critical.ClockAxisMode

/-! The signed kinetic projection of the two-point spectral remainder. -/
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
open Quadrature

variable {c e b S E H : ℝ}


def axisTarget (G D : KineticMatrix) (b : ℝ) (k : Grid 4) :=
  κ^2*b*axisValue G k-4*κ*axisValue D k

theorem axisTarget_trace {D : KineticMatrix}
    (hg : 0 < Real.sqrt G.det) (hs : ∀ i j, G i j = G j i)
    (hr : ∀ i j, D i j = D j i) (hb : 0 < b) :
    trace G (axisTarget G D b) = b*Profile.joined κ ((G⁻¹*D).trace/4/b) := by
  have he : axisTarget G D b = fun k => (-κ^2*b)*bowl G k+4*κ*bowl D k := by
    funext k
    unfold axisTarget axisValue bowl
    ring
  rw [he,trace_add,trace_scale,trace_scale,bowl_trace hs hg,trace,bowl_matrix hr,
    Profile.joined,jSlope_eq]
  field_simp
  ring

theorem axisTarget_bound {D : KineticMatrix} {k : Grid 4}
    (hG : matrixCube G (1/8)) (hD : ∀ i j, |D i j| ≤ 2)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) (hb : |b| ≤ 1) :
    |axisTarget G D b k| ≤ 4300 := by
  obtain ⟨hl,hu,_⟩ := axisMatrix_bounds hG hk
  have he := axisValue_bound hD hk
  have hg := κ_pos
  have hh : |κ^2*b| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_one₀ (pow_le_one₀ hg.le κ_le) (abs_nonneg _) hb
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hl,abs_mul (4*κ),abs_of_pos (by positivity : 0 < 4*κ)]
  linarith only [mul_le_mul hh hu hl zero_le_one,
    mul_le_mul κ_le he (abs_nonneg _) zero_le_one]

theorem massive_axis (hs : |S| ≤ 4300) (ht : 0 < t) (hd : t ≤ d)
    (he : |H-S/2| ≤ 670000000*d+5*E) :
    |2*Real.exp (-t)*H-S| ≤ 1350000000*d+10*E := by
  have hp := Real.exp_pos (-t)
  have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  rw [show 2*Real.exp (-t)*H-S =
    2*Real.exp (-t)*(H-S/2) - (1-Real.exp (-t))*S by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.exp (-t)),abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hu)]
  have h₁ := mul_le_mul_of_nonneg_right hu (abs_nonneg (H-S/2))
  have h₂ := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu)
  linarith only [h₁,h₂,Real.add_one_le_exp (-t),he,ht,hd]

def AxisBound (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t E : ℝ) : Prop :=
  ∀ i l, ∀ k,
    |gauss G (radiusTime t) 1 k*curvature r j t (direction i l) k -
    Quadrature.derivative G (shift r j t) (radiusTime t) (B r j G t) (direction i l) k|
    ≤ E * gauss G (radiusTime t) (1/2) k

theorem axis_error [IsProbabilityMeasure μ] (h : Valid r j)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det)
    (hG : matrixCube G (1/32)) (hs : ∀ i j, G i j = G j i)
    (hc : 1000000 ≤ c) (hC : 256 ≤ C) (hw : 0 < ω)
    (hu : radiusTime t ≤ 1/c^112)
    (hb : 0 < B r j G t) (hb' : B r j G t ≤ 1/c^14) (hb'' : 1/B r j G t ≤ c^18)
    (hD : ∀ i k, |shift r j t i k| ≤ 2/c^12)
    (hy : AxisBound r j G t (C/80*Profile.price (B r j G t) ω l u t)) :
    |U r j G t-B r j G t*Profile.joined κ (T r j G t/B r j G t)| ≤
      C*Profile.price (B r j G t) ω l u t := by
  let δ := 1/c^25
  let F := Profile.price (B r j G t) ω l u t
  have h₀ : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le h₀
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : 2 ≤ c^12 := by linarith only [hc,le_self_pow₀ h₀ (by decide : (12:ℕ) ≠ 0)]
  have h₂ : radiusTime t ≤ δ := hu.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₀ (by decide)))
  have h₃ : δ ≤ 1/128 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hc,le_self_pow₀ h₀ (by decide : (25:ℕ) ≠ 0)])
  have h₄ : radiusTime t*2 ≤ δ^4 := by
    refine (mul_le_mul_of_nonneg_right hu zero_le_two).trans ?_
    unfold δ
    rw [one_div_pow,← pow_mul,one_div,mul_comm,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ c^(25*4:ℕ) by positivity)).trans_eq
      (by rw [← pow_add,one_mul])
  have rule : Rule G (radiusTime t) δ := ⟨hg,hG,hs,Mass.pos t,hδ,h₃,h₄⟩
  have h₅ : ∀ i k, |shift r j t i k| ≤ 2 := fun i k =>
    (hD i k).trans (div_le_self (by norm_num) (one_le_pow₀ h₀))
  have h₆ : |B r j G t| ≤ 1 := by
    rw [abs_of_pos hb]
    exact hb'.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ h₀))
  have h₈ : 0 ≤ F := by unfold F Profile.price; positivity
  have hc' : 0 < C := by linarith only [hC]
  have hi : 1350000000*δ ≤ F := by
    refine le_trans ?_ ((floor hw).trans (covered h₀ hb hb''))
    unfold δ
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : 1350000000 ≤ c^2 := by nlinarith only [hc]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ c^23 by positivity)]
  let Y := axisTarget G (shift r j t) (B r j G t)
  have hf (i l) :
      |centeredDifference r j G t (direction i l) - Y (direction i l)| ≤ C*F/4 := by
    have hk := direction_bound i l
    have hz := (rule.derivative_sum h₅ hk h₆).add
      (third_loss rule (show 0 ≤ C/80*F by positivity)
        (Y := curvature r j t (direction i l))
        (F := Quadrature.derivative G (shift r j t) (radiusTime t) (B r j G t) (direction i l))
        (hy i l))
    simp only [add_zero,add_sub_cancel] at hz
    rw [h.curvature_eq _ ht ha hg hb]
    refine (massive_axis (axisTarget_bound rule.wide h₅ hk h₆)
      (Mass.pos t) h₂ hz.error).trans ?_
    linarith only [hi,h₈,mul_le_mul_of_nonneg_right hC h₈]
  have he : U r j G t = trace G (fun k => (B r j G t)⁻¹ * connectedEnergy r j k t) := by
    rw [U,trace_scale,div_eq_inv_mul]
  have hT : trace G Y = B r j G t*Profile.joined κ (T r j G t/B r j G t) :=
    axisTarget_trace hg hs (shift_symmetric r j t) hb
  rw [he,← hT]
  refine (Projection.trace_jump (a := C*F/4) rule.wide hg ?_).trans (by change 4*(C*F/4) ≤ C*F; linarith)
  intro i l
  have hY₀ : Y 0 = 0 := by simp [Y,axisTarget,axisValue,matrixForm,periodicFrequency,gridPoint]
  have hY (k) : Y (-k) = Y k := by
    simp only [Y,axisTarget,axisValue,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,
      Int.cast_neg,mul_neg,neg_mul,neg_neg]
  simp only [diff,hY₀,hY,add_self_div_two,← sub_div,abs_div,
    abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
  rw [← abs_neg]
  convert hf i l using 2
  unfold centeredDifference
  ring

end Backward
end Critical.TwoLoop.Physical

