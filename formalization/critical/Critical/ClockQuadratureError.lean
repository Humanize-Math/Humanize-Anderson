import Critical.ClockQuadratureMode
import Critical.ClockProfileBackwardBounds

/-! The lattice and massive errors fit inside the backward profile envelope. -/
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

theorem shift_symmetric (r : v.Retained) (j : ℕ) (t : ℝ) :
    ∀ i l, shift r j t i l = shift r j t l i := by
  apply Critical.Coordinates.extract_symmetric
  intro i l
  have he : direction i l = direction l i := by
    by_cases h : i = l
    · rw [h]
    · simp [direction,h,Ne.symm h,add_comm]
  simp only [diff,he]

theorem massive_error (hb : 0 < b) (hb' : b ≤ 1) (hs : |S| ≤ 4)
    (ht : 0 < t) (hd : t ≤ d)
    (he : |H-target κ b S/2| ≤ 60000*d+5*E) :
    |2*Real.exp (-(2*t))*H-target κ b S| ≤ 120100*d+10*E := by
  have hh : |target κ b S| ≤ 36 := by
    have hc := corr_bound κ_pos κ_le hb hb' (q := 1) (by rwa [mul_one])
    have he := mul_le_one₀ hb' (sq_nonneg κ) (pow_le_one₀ κ_pos.le κ_le)
    rw [target,abs_le]
    constructor <;> linarith only [abs_le.mp hc,he,κ_pos,κ_le,mul_nonneg hb.le (sq_nonneg κ)]
  have hp := Real.exp_pos (-(2*t))
  have hu := Real.exp_le_one_iff.mpr (by linarith only [ht] : -(2*t) ≤ 0)
  rw [show 2*Real.exp (-(2*t))*H-target κ b S =
    2*Real.exp (-(2*t))*(H-target κ b S/2) -
    (1-Real.exp (-(2*t)))*target κ b S by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.exp (-(2*t))),abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hu)]
  have h₁ := mul_le_mul_of_nonneg_right hu (abs_nonneg (H-target κ b S/2))
  have h₂ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu)
  linarith only [h₁,h₂,Real.add_one_le_exp (-(2*t)),he,ht,hd]

def ProfileBound (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t E : ℝ) : Prop :=
  ∀ k, |modeRatio r j t k - Quadrature.profile G (shift r j t) (radiusTime t) (B r j G t) k|
    ≤ E * Real.exp (arg G (radiusTime t) k/2)

theorem density_error [IsProbabilityMeasure μ] (h : Valid r j)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det)
    (hG : matrixCube G (1/32)) (hs : ∀ i j, G i j = G j i)
    (hc : 1000000 ≤ c) (hC : 256 ≤ C) (hw : 0 < ω)
    (hu : radiusTime t ≤ 1/c^112)
    (hb : 0 < B r j G t) (hb' : B r j G t ≤ 1/c^14)
    (hT : |T r j G t| ≤ 4*(1/c^12))
    (hD : ∀ i k, |shift r j t i k| ≤ 2/c^12)
    (hy : ProfileBound r j G t (C/320*envelope c ω l u t)) :
    |density r j G t-target κ (B r j G t) (T r j G t)| ≤ C/16*envelope c ω l u t := by
  let δ := 1/c^24
  let F := envelope c ω l u t
  have h₀ : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le h₀
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : 2 ≤ c^16 := by linarith only [hc,le_self_pow₀ h₀ (by decide : (16:ℕ) ≠ 0)]
  have h₂ : radiusTime t ≤ δ := hu.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₀ (by decide)))
  have h₃ : δ ≤ 1/128 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hc,le_self_pow₀ h₀ (by decide : (24:ℕ) ≠ 0)])
  have h₄ : radiusTime t*2 ≤ δ^4 := by
    refine (mul_le_mul_of_nonneg_right hu zero_le_two).trans ?_
    unfold δ
    rw [one_div_pow,← pow_mul,one_div,mul_comm,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ c^(24*4:ℕ) by positivity)).trans_eq
      (by rw [← pow_add,one_mul])
  have rule : Rule G (radiusTime t) δ := ⟨hg,hG,hs,Mass.pos t,hδ,h₃,h₄⟩
  have h₅ : ∀ i k, |shift r j t i k| ≤ 2 := fun i k =>
    (hD i k).trans (div_le_self (by norm_num) (one_le_pow₀ h₀))
  have h₆ : B r j G t ≤ 1 := hb'.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ h₀))
  have h₇ : |T r j G t| ≤ 4 := hT.trans
    (mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr (one_le_pow₀ h₀)))
  have h₈ : 0 ≤ F := (show 0 ≤ 1/c^23 by positivity).trans (floor hw)
  have hc' : 0 < C := by linarith only [hC]
  have hz := rule.observed h₅ (shift_symmetric r j t)
    (by rwa [abs_of_pos hb] : |B r j G t| ≤ 1) (show 0 ≤ C/320*F by positivity)
    (Y := modeRatio r j t) hy
  rw [h.density_eq ht ha hg hb]
  refine (massive_error hb h₆ h₇ (Mass.pos t) h₂ hz.error).trans ?_
  have hi : 120100*δ ≤ F := by
    refine le_trans ?_ (floor hw)
    unfold δ
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ c^23 by positivity),
      show 0 ≤ c^23 by positivity]
  change 120100*δ+10*(C/320*F) ≤ C/16*F
  linarith only [hi,h₈,mul_le_mul_of_nonneg_right hC h₈]

end Backward
end Critical.TwoLoop.Physical

