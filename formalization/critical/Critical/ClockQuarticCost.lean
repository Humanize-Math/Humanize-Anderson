import Critical.ClockQuarticEdge

/-! The two seminorms for the disconnected mean contractions follow from the same edge estimate. -/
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




namespace Quartic









def reserve (N o u t : ℝ) :=
  (tiny N^736 + Real.exp (-(t-o)) + Real.exp (-(u-t)))/1000000000000

theorem mean_cost {H : ℝ} (hG : matrixCube G (1/8)) (hp : 0 ≤ H)
    (h : ∀ k, |edgeError r G j t k| ≤ 42*radiusTime t*(1+axisValue G k)*H) :
    PairSize G t (meanError r G j t) (22000*H) := by
  intro k
  let f := edgeError r G j t
  let s := radiusTime t
  let a := axisValue G k
  let w := Stable.damp G k t
  have ha : 0 ≤ a := form_nonneg hG _
  have hs : 0 < s := Mass.pos _
  have hw : w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [arg_nonneg hG (Mass.pos t) k])
  have hw' : 0 < w := Real.exp_pos _
  have h₀ : |f 0| ≤ 42*s*H := by
    have hh := h 0
    rw [show axisValue G 0 = 0 by simp [axisValue,matrixForm,periodicFrequency,gridPoint],
      add_zero,mul_one] at hh
    exact hh
  constructor
  · change |w*(2*(f k+f 0))/s/(1+a)| ≤ _
    rw [abs_div,abs_div,abs_mul,abs_of_pos hw',abs_of_pos hs,abs_of_pos (by positivity : 0 < 1+a),
      div_le_iff₀ (by positivity),div_le_iff₀ hs,abs_mul,abs_of_pos (zero_lt_two' ℝ)]
    refine (mul_le_of_le_one_left (by positivity) hw).trans ?_
    have hk : |f k| ≤ 42*s*(1+a)*H := h k
    linarith only [abs_add_le (f k) (f 0),hk,h₀,mul_nonneg hs.le hp,
      mul_nonneg (mul_nonneg hs.le ha) hp]
  intro i l
  let m := direction i l
  have hm : axisValue G m ≤ 256 := by
    unfold axisValue m
    linarith only [(hG.elliptic (periodicFrequency 1 (direction i l))).2,direction_bound i l]
  have hm' : axisValue G (-m) = axisValue G m := neg_injective (bowl_even m)
  have he : |f m| ≤ 42*s*(1+256)*H := (h m).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left hm 1) (by positivity)) hp)
  have he' : |f (-m)| ≤ 42*s*(1+256)*H := (h (-m)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (hm'.le.trans hm) 1) (by positivity)) hp)
  change |w*((2*(f k+f m)+2*(f k+f (-m)))/2-2*(f k+f 0))/s| ≤ _
  rw [abs_div,abs_mul,abs_of_pos hw',abs_of_pos hs,div_le_iff₀ hs]
  apply (mul_le_of_le_one_left (abs_nonneg _) hw).trans
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp he',abs_le.mp h₀,mul_nonneg hs.le hp]

theorem margin {M o : ℝ} (hN : 0 < N) (hm : N ≤ M) (hc : 1000000 ≤ N^(1/16:ℝ))
    (hC : 1 ≤ C) (hω : 0 < ω) (hu : ω ≤ 1) (hs : 1 ≤ C*ω)
    (hl : o ≤ l) (ht : o ≤ t) (h₁ : t ≤ u) :
    22000*reserve M o u t ≤ pairPrice N C ω l u t := by
  have hn : N = (N^(1/16:ℝ))^16 := by rw [← Real.rpow_mul_natCast hN.le]; norm_num
  have hh : Real.exp (-(t-o)) ≤ Real.exp (-ω*(t-l)) := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left hl hω.le])
  have hx : Real.exp (-(u-t)) ≤ Real.exp (-ω*(u-t)) := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h₁)])
  have h₀ := hh.trans (le_mul_of_one_le_left (Real.exp_pos _).le hs)
  have h₂ := hx.trans (le_mul_of_one_le_left (Real.exp_pos _).le hs)
  have htiny : tiny M^736 ≤ tiny N^736 := pow_le_pow_left₀ (tiny_pos (hN.trans_le hm)).le
    (Real.rpow_le_rpow_of_nonpos hN hm (by norm_num)) _
  have hz : 0 ≤ tiny M^736 := pow_nonneg (tiny_pos (hN.trans_le hm)).le _
  have hb := htiny.trans (le_mul_of_one_le_left (hz.trans htiny) hC)
  unfold reserve pairPrice Stable.weight
  rw [← (WickPrefix.floor_bounds hc hn).1]
  linarith only [h₀,h₂,hb,hz,Real.exp_pos (-(t-o)),Real.exp_pos (-(u-t))]

end Quartic
end Character
end Critical.TwoLoop.Physical
