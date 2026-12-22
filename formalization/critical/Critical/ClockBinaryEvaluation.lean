import Critical.ClockBinaryProduct

/-! Evaluation of the binary generator with the measured covariance and the exact matrix heat multiplier. -/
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



omit [IsProbabilityMeasure μ] in
theorem unweight {x H : ℝ} {k : Grid 4} (hG : matrixCube G (1/8)) (ht : radiusTime t ≤ 1)
    (h : |readAt G t k x| ≤ H/200) :
    |gauss G (radiusTime t) (1/2) k*x| ≤ H/40 := by
  let a := arg G (radiusTime t) k
  have ha : 0 ≤ a := arg_nonneg hG (Mass.pos t) k
  have hH : 0 ≤ H := by linarith only [h,abs_nonneg (readAt G t k x)]
  have hg : 0 < 1+axisValue G k := add_pos_of_pos_of_nonneg zero_lt_one (form_nonneg hG _)
  have he : (radiusTime t+a)*Real.exp (a/4) ≤ 5*Real.exp (a/2) := by
    have hh := Real.add_one_le_exp (a/4)
    rw [show a/2 = a/4+a/4 by ring,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hh,ht,ha]) (Real.exp_pos _).le
  rw [readAt,abs_div,abs_of_pos hg,div_le_iff₀ hg] at h
  have hz : |x| ≤ H/40 * Real.exp (a/2) := by
    refine (Stable.unweight h).trans ?_
    have hx : radiusTime t*(1+axisValue G k) = radiusTime t+a := by
      unfold a arg axisValue
      ring
    rw [show radiusTime t*(H/200*(1+axisValue G k))*Real.exp (a/4) =
      H/200*((radiusTime t+a)*Real.exp (a/4)) by rw [← hx]; ring]
    linarith only [mul_le_mul_of_nonneg_left he hH]
  rw [gauss,abs_mul,abs_of_pos (Real.exp_pos _),show -(1/2)*arg G (radiusTime t) k = -(a/2) by
    unfold a; ring,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hz.trans_eq (mul_comm _ _)

variable (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
  (hs : Stationary μ (r.field j t) t)
  (hp : 0 < r.profile j t)
  (ha : v.p.a.ω = matrixSymbol G)
include hi hs hp ha

theorem evaluation (h : Valid r j) (hx : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (k : Grid 4) :
    binaryTerm r j t k =
      4*Real.exp (-radiusTime t)*(axisRatio r j t 0 k +
      gauss G (radiusTime t) (1/2) k ^2 *
        ((axisRatio r j t 0 k)^2+ratio r j t k*axisRatio r j t 0 k)) := by
  let τ := radiusTime t
  let W := gauss G τ (1/2) k
  have ht := Mass.pos t
  have hv : Mass.multiplier v.p.a t k = 2*τ*Real.exp (-τ)*W^2 := by
    rw [Mass.multiplier,ha,freeHeatSymbol]
    unfold W gauss
    rw [mul_assoc (2*τ),← Real.exp_nat_mul,← Real.exp_add]
    change 2*τ*Real.exp (-τ*(1+axisValue G k)) = _
    unfold axisValue arg
    congr 2
    push_cast
    ring
  have hn : Mass.multiplier v.p.a t (-k) = Mass.multiplier v.p.a t k := by
    rw [Mass.multiplier,Mass.multiplier,ha,symbol_even]
  have hz : Mass.multiplier v.p.a t 0 = 2*τ*Real.exp (-τ) := by
    rw [Mass.multiplier,ha,symbol_zero,freeHeatSymbol,mul_one]
  rw [binaryTerm,binary,hn,hv,hz,actual hi hs,axisRatio,
    show covariance μ (r.field j t) 0 0 = r.profile j t from real_spectrum h hx]
  change ((2*τ*Real.exp (-τ)*W^2+2*τ*Real.exp (-τ)*W^2)*axisSpectrum r j t 0 k^2 +
    2*(2*τ*Real.exp (-τ))*axisSpectrum r j t 0 k*r.profile j t +
    2*(2*τ*Real.exp (-τ)*W^2)*mixedPair μ (r.field j t) k*axisSpectrum r j t 0 k) /
      (τ*r.profile j t^2) = 4*Real.exp (-τ)*(axisSpectrum r j t 0 k/r.profile j t+
        W^2*((axisSpectrum r j t 0 k/r.profile j t)^2+
          mixedPair μ (r.field j t) k/r.profile j t*(axisSpectrum r j t 0 k/r.profile j t)))
  change 0 < τ at ht
  field_simp
  ring

end Diagonal
end Character
end Critical.TwoLoop.Physical
