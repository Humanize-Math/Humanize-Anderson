import Critical.ClockCharacterCubic

/-! Combine the deterministic profiles with the weighted random insertion charges. -/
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

theorem pair_formula (hp : 0 < r.profile j t) (G : KineticMatrix) (k : Grid 4) :
    Stable.pairValue r G k j t = constantTerm G (shift r j t) t (B r j G t) k -
      first μ (r.field j t) G t k / r.profile j t := by
  rw [Stable.pairValue,Stable.seminorm,Backward.covarianceDefect,direct_zero,axisRatio]
  unfold constantTerm first firstDiff
  rw [show Force.PairHeat.charge μ (r.field j t) = r.profile j t from rfl,
    show covariance μ (r.field j t) 0 k = axisSpectrum r j t 0 k from rfl]
  have he (f g a b c : ℝ) (hp : 0 < c) :
      a*(f/c-g)/b/(1+axisValue G k) = a/(1+axisValue G k)*(1-g)/b -
        a/(1+axisValue G k)*(c-f)/b/c := by
    rw [show (c-f) = (1-f/c)*c by rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne'],
      ← mul_assoc, mul_div_right_comm _ c b,mul_div_cancel_right₀ _ hp.ne']
    ring
  exact he _ _ _ _ _ hp

theorem axis_formula (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (k m : Grid 4) :
    Stable.axisValueAt r G m k j t =
      -(second μ (r.field j t) G t k m / r.profile j t) - angleTerm G (shift r j t) t (B r j G t) k m := by
  simp only [Stable.axisValueAt,Stable.seminorm,Backward.covarianceDefect,axisRatio,
    second,secondDiff,angleTerm,jet,
    show ∀ p, covariance μ (r.field j t) p k = axisSpectrum r j t p k from fun _ => rfl]
  ring

theorem cubic_formula (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (k : Grid 4) :
    Stable.thirdValue r G k j t = third μ (r.field j t) G t k / (r.profile j t)^2 -
      thirdTerm G (shift r j t) t (B r j G t) k := by
  unfold Stable.thirdValue third thirdRatio cubicProfile thirdTerm
  ring

theorem pay {a b x y K : ℝ} (hN : 10000000000000 ≤ N)
    (hK : K ≤ 2000000000000) (hh : |a-b| ≤ K*(2/N^5)) (hu : |x-y| ≤ modeFee N/2) :
    |(a-x)-(b-y)| ≤ modeFee N := by
  have hn : 0 < N := by linarith only [hN]
  have he : K*(2/N^5) ≤ modeFee N/2 := by
    unfold modeFee
    rw [← mul_div_assoc]
    rw [show 1/N^4/2 = 1/(N^4*2) by ring,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 ≤ N^4 by positivity, mul_le_mul_of_nonneg_right hK (show 0 ≤ N^4 by positivity),
      mul_le_mul_of_nonneg_right hN (show 0 ≤ N^4 by positivity)]
  rw [show (a-x)-(b-y) = (a-b)-(x-y) by ring]
  exact (abs_sub _ _).trans (by linarith only [hh,hu,he])

structure Switch (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t H : ℝ) : Prop where
  pair : ∀ k, |Stable.pairValue r G k j t-Stable.pairValue r G k (j+1) t| ≤ H
  axis : ∀ k i l, let m := direction i l
    |Stable.axisValueAt r G m k j t-Stable.axisValueAt r G m k (j+1) t| ≤ H
  cubic : ∀ k, |Stable.thirdValue r G k j t-Stable.thirdValue r G k (j+1) t| ≤ H

theorem switch (hN : 10000000000000 ≤ N) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (hg : 1/2 ≤ Real.sqrt G.det) (ht : radiusTime t ≤ 1)
    (hp : (1/2)/N ≤ r.profile j t) (hq : (1/2)/N ≤ r.profile (j+1) t)
    (hD : ∀ i l, |shift r j t i l-shift r (j+1) t i l| ≤ 2/N^5)
    (h : Charges μ (r.field j t) (r.field (j+1) t) G t N) :
    Switch r G j t (modeFee N) := by
  have hn : 0 < N := by linarith only [hN]
  have hn' : 1 ≤ N := by linarith only [hN]
  have hg' : 0 < Real.sqrt G.det := by linarith only [hg]
  have hp' : 0 < r.profile j t := lt_of_lt_of_le (by positivity) hp
  have hq' : 0 < r.profile (j+1) t := lt_of_lt_of_le (by positivity) hq
  have hd : 0 ≤ 2/N^5 := by positivity
  have hm : |B r j G t-B r (j+1) G t| ≤ 2/N^5 := by
    rw [B,B,← sub_div,abs_div,abs_of_pos hg',div_le_iff₀ hg']
    refine h.mass.trans ?_
    unfold chargeFee
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have he : 1 ≤ 2*Real.sqrt G.det := by linarith only [hg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
    rw [one_mul,one_mul,pow_succ N 5]
    linarith only [mul_le_mul_of_nonneg_right hn' (show 0 ≤ N^5 by positivity),
      show 0 ≤ N^5 by positivity]
  constructor
  · intro k
    rw [pair_formula hp',pair_formula hq']
    exact pay hN (K:=21) (by norm_num) (constant_change hG hd hD hm k t)
      (normalized hn' hp hq h.mass (h.single k).1 (h.single k).2)
  · intro k i l m
    rw [axis_formula,axis_formula]
    have hu := normalized hn' hp hq h.mass (h.double k i l).1 (h.double k i l).2
    have hh := angle_change hG hs hd hD hm k t ht i l
    rw [show ∀ f g h i : ℝ, (-f-g)-(-h-i) = ((-g)-f)-((-i)-h) from fun _ _ _ _ => by ring]
    refine pay hN (K := 2000000000000) le_rfl ?_ hu
    rwa [neg_sub_neg,abs_sub_comm]
  · intro k
    rw [cubic_formula,cubic_formula]
    have hu := normalized_sq hn' hp hq h.mass (h.cubic k).1 (h.cubic k).2
    have hh := third_change hG hd hD hm k t
    rw [show ∀ f g h i : ℝ, (f-g)-(h-i) = -((g-f)-(i-h)) from fun _ _ _ _ => by ring,abs_neg]
    exact pay hN (K:=1000) (by norm_num) hh hu

end Character
end Critical.TwoLoop.Physical
