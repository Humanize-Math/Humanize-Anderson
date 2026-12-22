import Critical.ClockBinaryEvaluation

/-! The two Wick pair equations imply the complete binary error. -/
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


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]


namespace Diagonal




theorem price_binary {H : ℝ} (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
    (hs : Stationary μ (r.field j t) t) (hp : 0 < r.profile j t)
    (ha : v.p.a.ω = matrixSymbol G) (hG : matrixCube G (1/8))
    (h : Valid r j) (hx : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (hr : Mean.Preserves (r.field j t))
    (he : ∀ k, covariance μ (r.field j t) 0 (-k) = covariance μ (r.field j t) 0 k)
    (ht : radiusTime t ≤ 1) (hτ : radiusTime t ≤ H/256)
    (hR : (Mean.pairCost μ (r.field j t) t / r.profile j t)^2 ≤ H/256)
    (hc : ∀ k, |Stable.pairValue r G k j t| ≤ H/200 ∧ |along r G k j t| ≤ H/200) :
    ThirdSize G t (binaryError r G j t) H := by
  intro k
  let W := gauss G (radiusTime t) (1/2) k
  have hw : 0 < W := Real.exp_pos _
  have h₀ := arg_nonneg hG (Mass.pos t) k
  have hw₁ : W ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h₀)
  have hw₂ : W ≤ Stable.damp G k t := Real.exp_le_exp.mpr (by linarith only [h₀])
  have hd {x R : ℝ} (h : Stable.damp G k t * |x| ≤ R) : |W*x| ≤ R := by
    rw [abs_mul,abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_right hw₂ (abs_nonneg _)).trans h
  have hE : |Real.exp (-radiusTime t)-1| ≤ radiusTime t := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Mass.pos t).le)))]
    linarith only [Real.add_one_le_exp (-radiusTime t)]
  have he₁ := (hc k).1
  rw [Stable.pairValue,Backward.covarianceDefect,direct_zero] at he₁
  have hc' : Quadrature.profile G (shift r j t) (radiusTime t) (B r j G t) k =
      1+pairCorrection G (shift r j t) (radiusTime t) (B r j G t) 3 k := by
    unfold Quadrature.profile pairCorrection
    ring
  rw [hc'] at he₁
  have h₁ := unweight (G:=G) (k:=k) hG ht he₁
  have hx₂ := (hc k).2
  rw [along,defect] at hx₂
  have h₂ := unweight (G:=G) (k:=k) hG ht hx₂
  have h₃ := hd (Pin.normalized hi hs hG hp he k).1
  have h₄ := hd (normalized hi hs hp hr hG k).1
  have hh := product_cost hw.le hw₁ h₃ h₄ h₁ h₂ hE ht hτ hR
  rw [binaryError,evaluation hi hs hp ha h hx,binaryTarget]
  rw [show Real.exp (-arg G (radiusTime t) k) = gauss G (radiusTime t) (1/2) k ^2 by
    rw [gauss,← Real.exp_nat_mul]; congr 1; push_cast; ring]
  exact hh

end Diagonal
end Character
end Critical.TwoLoop.Physical
