import Critical.ClockLinearPass

/-! The first pass controls the scalar triple trace and hence its coefficient in the second pass. -/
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





namespace Coefficient


variable {z H : ℝ}


open Stable


variable [IsProbabilityMeasure μ]

theorem Small.gain (h : Small r G j t z) (hH : 0 ≤ H)
    (hy : ∀ k, |thirdValue r G k j t| ≤ 32*H+z^200)
    (hv : Valid r j) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hp : 0 < r.profile j t)
    (q : Rule G (radiusTime t) d) (hu : radiusTime t ≤ d) (hd : d ≤ z^200) :
    (∀ k, |gauss G (radiusTime t) (1/2) k*
      (thirdRatio r j t k - primary G (radiusTime t) k)| ≤ 32*H+2*z^200) ∧
    |J r j G t-16*κ| ≤ 60000*(H+z^200) := by
  have h₀ : 1000*z^360 ≤ z^200 := by
    linarith only [h.mono 201 360 (by decide),mul_le_mul_of_nonneg_right h.upper
      (pow_nonneg h.positive.le 200),pow_nonneg h.positive.le 200]
  have h₁ (k) : |gauss G (radiusTime t) (1/2) k*
      (thirdRatio r j t k - primary G (radiusTime t) k)| ≤ 32*H+2*z^200 := by
    rw [← sub_add_sub_cancel (thirdRatio r j t k) (cubicProfile r j G t k)
      (primary G (radiusTime t) k),mul_add]
    exact (abs_add_le ..).trans ((add_le_add (hy k)
      ((h.profile_deviation k).trans h₀)).trans_eq (by ring))
  exact ⟨h₁,(J_estimate hv ht ha hp q hu (by positivity) h₁).trans
    (by linarith only [hd,hH,pow_nonneg h.positive.le 200])⟩

omit [IsProbabilityMeasure μ] in
theorem loop_identity (hg : 0 < Real.sqrt G.det) (hp : 0 < r.profile j t)
    (hl : flux r j t / r.profile j t = loopRate r j t)
    (hf : flux r j t = 2*Mass.triple μ (r.field j t) v.p.a t +
      8*amplitude r j t*r.profile j t) :
    loopRate r j t = (J r j G t-16*κ)*B r j G t+8*Pin.bulk r G j t+8*κ*B r j G t := by
  rw [← hl,hf,J,Pin.bulk,B]
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
theorem identity (h : loopRate r j t = (J r j G t-16*κ)*B r j G t+
      8*Pin.bulk r G j t+8*κ*B r j G t)
    (ha : v.p.a.ω = matrixSymbol G) (k) :
    factor r j t k-target r G j t k =
      -4*Pin.bulk r G j t + 2*edgeError r G j t k - 2*B r j G t*(J r j G t - 16*κ) := by
  have he : edgeRate r j t 0 = 2*amplitude r j t := by
    rw [edgeRate,Mass.multiplier,ha,symbol_zero,amplitude,freeHeatSymbol,mul_one]
    ring
  rw [factor,h,target,edgeError,he,meanShape,Pin.bulk]
  ring

end Coefficient
end Character
end Critical.TwoLoop.Physical
