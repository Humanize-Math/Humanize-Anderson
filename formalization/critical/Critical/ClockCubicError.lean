import Critical.ClockCubicMode

/-! The projected cubic test from frequency-resolved cumulant remainders. -/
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


theorem massive_third (hb : 0 < b) (hb' : b ≤ 1) (hs : |S| ≤ 4)
    (ht : 0 < t) (hd : t ≤ d)
    (he : |H-(16*κ+b*Profile.third κ (S/b))/4| ≤ 1308000*d+5*E) :
    |4*Real.exp (-t)*H-(16*κ+b*Profile.third κ (S/b))| ≤ 5233000*d+20*E := by
  let R := 16*κ+b*Profile.third κ (S/b)
  have hh : |R| ≤ 220 := by
    have hc := third_bound κ_pos κ_le hb hb' (q := 1) (by rwa [mul_one])
      (J₀ := R) (C := 0) (E := 0) (by unfold R; simp)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hc,κ_pos,κ_le]
  have hp := Real.exp_pos (-t)
  have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  change |H-R/4| ≤ _ at he
  change |4*Real.exp (-t)*H-R| ≤ _
  rw [show 4*Real.exp (-t)*H-R =
    4*Real.exp (-t)*(H-R/4) - (1-Real.exp (-t))*R by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 4*Real.exp (-t)),abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hu)]
  have h₁ := mul_le_mul_of_nonneg_right hu (abs_nonneg (H-R/4))
  have h₂ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu)
  linarith only [h₁,h₂,Real.add_one_le_exp (-t),he,ht,hd]

def ThirdBound (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t E : ℝ) : Prop :=
  ∀ k, |gauss G (radiusTime t) 1 k*thirdRatio r j t k -
    cubic G (shift r j t) (radiusTime t) (B r j G t) k|
    ≤ E * gauss G (radiusTime t) (1/2) k

theorem third_loss {G : KineticMatrix} {Y F : Grid 4 → ℝ}
    (h : Rule G t d) (he : 0 ≤ E)
    (hy : ∀ k, |gauss G t 1 k * Y k-F k| ≤ E*gauss G t (1/2) k) :
    Approx (wt G t) (fun k => gauss G t 1 k * Y k-F k) 0 (5*E) := by
  let Z (k : Grid 4) := (gauss G t 1 k*Y k - F k)/gauss G t 1 k
  have hp (k) : 0 < gauss G t 1 k := Real.exp_pos _
  have hh (k) : |Z k| ≤ E*Real.exp (arg G t k/2) := by
    unfold Z
    rw [abs_div,abs_of_pos (hp k),div_le_iff₀ (hp k)]
    refine (hy k).trans_eq ?_
    unfold gauss
    rw [mul_assoc,← Real.exp_add,show arg G t k/2 + -1*arg G t k =
      -(1/2)*arg G t k by ring]
  have hf := h.loss he hh
  have hz (k : Grid 4) : gauss G t 1 k*Z k = gauss G t 1 k*Y k - F k :=
    mul_div_cancel₀ _ (hp k).ne'
  simp only [hz] at hf
  exact hf

theorem cubic_error [IsProbabilityMeasure μ] (h : Valid r j)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det)
    (hG : matrixCube G (1/32)) (hs : ∀ i j, G i j = G j i)
    (hc : 1000000 ≤ c) (hC : 256 ≤ C) (hw : 0 < ω)
    (hu : radiusTime t ≤ 1/c^112)
    (hb : 0 < B r j G t) (hb' : B r j G t ≤ 1/c^14) (hb'' : 1/B r j G t ≤ c^18)
    (hT : |T r j G t| ≤ 4*(1/c^12))
    (hD : ∀ i k, |shift r j t i k| ≤ 2/c^12)
    (hy : ThirdBound r j G t (C/40*Profile.price (B r j G t) ω l u t)) :
    |Physical.J r j G t-(16*κ+B r j G t*Profile.third κ (T r j G t/B r j G t))| ≤
      C*Profile.price (B r j G t) ω l u t := by
  let δ := 1/c^24
  let F := Profile.price (B r j G t) ω l u t
  have h₀ : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le h₀
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : 3 ≤ c^16 := by linarith only [hc,le_self_pow₀ h₀ (by decide : (16:ℕ) ≠ 0)]
  have h₂ : radiusTime t ≤ δ := hu.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₀ (by decide)))
  have h₃ : δ ≤ 1/128 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hc,le_self_pow₀ h₀ (by decide : (24:ℕ) ≠ 0)])
  have h₄ : radiusTime t*3 ≤ δ^4 := by
    refine (mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 3)).trans ?_
    unfold δ
    rw [one_div_pow,← pow_mul,one_div,mul_comm,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ c^(24*4:ℕ) by positivity)).trans_eq
      (by rw [← pow_add,one_mul])
  have rule : Range G (radiusTime t) δ :=
    ⟨⟨hg,hG,hs,Mass.pos t,hδ,h₃,by linarith only [Mass.pos t,h₄]⟩,h₄⟩
  have h₅ : ∀ i k, |shift r j t i k| ≤ 2 := fun i k =>
    (hD i k).trans (div_le_self (by norm_num) (one_le_pow₀ h₀))
  have h₆ : B r j G t ≤ 1 := hb'.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ h₀))
  have h₇ : |T r j G t| ≤ 4 := hT.trans
    (mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr (one_le_pow₀ h₀)))
  have h₈ : 0 ≤ F := by unfold F Profile.price; positivity
  have hc' : 0 < C := by linarith only [hC]
  have hz := (rule.cubic_sum h₅ (shift_symmetric r j t)
    (by rwa [abs_of_pos hb] : |B r j G t| ≤ 1) hb).add
      (third_loss rule.toRule (show 0 ≤ C/40*F by positivity)
        (Y := thirdRatio r j t)
        (F := cubic G (shift r j t) (radiusTime t) (B r j G t)) hy)
  simp only [add_zero,add_sub_cancel] at hz
  rw [h.third_eq ht ha hg hb]
  refine (massive_third hb h₆ h₇ (Mass.pos t) h₂ hz.error).trans ?_
  have hi : 5233000*δ ≤ 6*F := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((floor hw).trans (covered h₀ hb hb'')) (by norm_num : (0:ℝ) ≤ 6))
    unfold δ
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ c^23 by positivity),
      show 0 ≤ c^23 by positivity]
  change 5233000*δ+20*(C/40*F) ≤ C*F
  linarith only [hi,h₈,mul_le_mul_of_nonneg_right hC h₈]

end Backward
end Critical.TwoLoop.Physical

