import Critical.ClockWickAngle

/-! Estimate the transport residual as a product of the covariance defect and the rates. -/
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



namespace Pin

variable {T : ℝ} (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
  (hs : Stationary μ (r.field j t) t)
  (hG : matrixCube G (1/8))
  (hp : 0 < r.profile j t)
  (he : ∀ k, covariance μ (r.field j t) 0 (-k) = covariance μ (r.field j t) 0 k)
  (hedge : ∀ k, |edgeRate r j t k| ≤ T) (hloop : |loopRate r j t| ≤ T)
  (hv : ∀ k, edgeRate r j t (-k) = edgeRate r j t k)
  (hd : ∀ i l, |edgeRate r j t (direction i l) - edgeRate r j t 0| ≤ radiusTime t*T)

include hi hs hG hp he

theorem normalized (k : Grid 4) :
    Stable.damp G k t * |axisRatio r j t 0 k - 1| ≤
      Mean.pairCost μ (r.field j t) t / r.profile j t ∧
    Stable.damp G k t/(1+axisValue G k) * |axisRatio r j t 0 k - 1| ≤
      (allowance*radiusTime t)*(Mean.pairCost μ (r.field j t) t / r.profile j t) := by
  have hh : |axisRatio r j t 0 k - 1| = |firstDiff μ (r.field j t) k| / r.profile j t := by
    rw [axisRatio,div_sub_one hp.ne',abs_div,abs_of_pos hp,abs_sub_comm]
    rfl
  rw [hh,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (scalar hi hs hG k) hp.le,
    div_le_div_of_nonneg_right (point hi hs hG k (he k)) hp.le⟩

omit he in
theorem angular_ratio (ht : radiusTime t ≤ 1) (k : Grid 4) (i l : Fin 4) :
    let m := direction i l
    Stable.damp G k t * |(axisRatio r j t m k + axisRatio r j t (-m) k)/2 - axisRatio r j t 0 k| ≤
      (allowance*radiusTime t)*(Mean.pairCost μ (r.field j t) t / r.profile j t) := by
  intro m
  have hh : |(axisRatio r j t m k + axisRatio r j t (-m) k)/2 - axisRatio r j t 0 k| =
      |secondDiff μ (r.field j t) k m| / r.profile j t := by
    simp only [axisRatio,← add_div,div_right_comm _ (r.profile j t),← sub_div,
      abs_div,abs_of_pos hp,abs_sub_comm _ (axisSpectrum r j t 0 k)]
    rfl
  rw [hh,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (angular hi hs hG ht k i l) hp.le

def drift (r : v.Retained) (j : ℕ) (t : ℝ) (m k : Grid 4) :=
  2*(edgeRate r j t k + edgeRate r j t m) - loopRate r j t

omit hi hs hG hp he [IsProbabilityMeasure μ] in
theorem drift_bound (h₁ : ∀ k, |edgeRate r j t k| ≤ T) (h₂ : |loopRate r j t| ≤ T)
    (m k : Grid 4) : |drift r j t m k| ≤ 5*T := by
  rw [drift,abs_le]
  constructor <;> linarith only [abs_le.mp (h₁ k),abs_le.mp (h₁ m),abs_le.mp h₂]

include hedge hloop hv hd

theorem transport (ht : radiusTime t ≤ 1) :
    PairSize G t (transportError r j t)
      (7*T*allowance*(Mean.pairCost μ (r.field j t) t / r.profile j t)) := by
  intro k
  let R := Mean.pairCost μ (r.field j t) t / r.profile j t
  let s := Stable.damp G k t
  let τ := radiusTime t
  have hc : 0 ≤ T := (abs_nonneg _).trans hloop
  have ha : 1 ≤ allowance := by linarith only [allowance_lo]
  have hτ : 0 < τ := Mass.pos _
  have hs' : 0 < s := Real.exp_pos _
  have he' : 0 ≤ axisValue G k := form_nonneg hG _
  obtain ⟨hn,hb⟩ := normalized hi hs hG hp he k
  have hr : 0 ≤ R := (mul_nonneg hs'.le (abs_nonneg _)).trans hn
  constructor
  · have hh := mul_le_mul (drift_bound hedge hloop 0 k) hb
      (mul_nonneg (div_nonneg hs'.le (by positivity)) (abs_nonneg _)) (by positivity)
    change |s*(drift r j t 0 k*(axisRatio r j t 0 k-1))/τ/(1+axisValue G k)| ≤ 7*T*allowance*R
    rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos hs',abs_of_pos hτ,abs_of_pos (by positivity : 0 < 1+axisValue G k)]
    rw [show s*(|drift r j t 0 k| * |axisRatio r j t 0 k-1|)/τ/(1+axisValue G k) =
        |drift r j t 0 k| *(s/(1+axisValue G k)* |axisRatio r j t 0 k-1|)/τ by ring,
      div_le_iff₀ hτ]
    exact hh.trans (by change 5*T*(allowance*τ*R) ≤ _
                       linarith only [show 0 ≤ T*τ*allowance*R by positivity])
  · intro i l
    let m := direction i l
    let f := axisRatio r j t
    let v := drift r j t
    let g := transportError r j t
    let Y := (f m k+f (-m) k)/2-f 0 k
    have hu := angular_ratio hi hs hG hp ht k i l
    have hh := mul_le_mul (drift_bound hedge hloop m k) hu
      (mul_nonneg hs'.le (abs_nonneg _)) (by positivity)
    have hh' := mul_le_mul (hd i l) hn (mul_nonneg hs'.le (abs_nonneg _)) (by positivity)
    have heq : s*((g m k+g (-m) k)/2-g 0 k) =
        v m k*(s*Y)+2*((edgeRate r j t m-edgeRate r j t 0)*(s*(f 0 k-1))) := by
      unfold g v Y f transportError drift
      rw [hv]
      ring
    change |s*((g m k+g (-m) k)/2-g 0 k)/τ| ≤ 7*T*allowance*R
    rw [heq,abs_div,abs_of_pos hτ,div_le_iff₀ hτ]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_pos hs',abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
    have hu' := add_le_add hh (mul_le_mul_of_nonneg_left hh' zero_le_two)
    refine hu'.trans ?_
    change 5*T*(allowance*τ*R)+2*(τ*T*R) ≤ _
    linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ T*τ*R by positivity)]

end Pin
end Character
end Critical.TwoLoop.Physical
