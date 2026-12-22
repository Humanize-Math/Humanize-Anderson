import Critical.ClockLinearGain

/-! First pass for the verified third mode, with the linear coefficient in the homogeneous term. -/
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

structure Coarse (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t z H : ℝ) : Prop where
  small : Small r G j t z
  binary : ThirdSize G t (binaryError r G j t) H
  box : ThirdSize G t (boxError r G j t) H
  motion : ThirdSize G t (cubicMotion r G j t) H
  split : ∀ k, slopeThird r j t k - cubicGenerator r j G t k =
    binaryError r G j t k + boxError r G j t k + linearError r G j t k - cubicMotion r G j t k

theorem Coarse.cost (h : Coarse r G j t z H) (k) :
    |thirdCost r G k j t-factor r j t k*thirdValue r G k j t| ≤ 3*H+z^200/8 := by
  let w := gauss G (radiusTime t) (1/2) k
  have he : thirdCost r G k j t-factor r j t k*thirdValue r G k j t =
      w*binaryError r G j t k + w*boxError r G j t k +
      w*(factor r j t k*cubicProfile r j G t k - target r G j t k*primary G (radiusTime t) k) -
      w*cubicMotion r G j t k := by
    rw [thirdCost,thirdValue,h.split]
    unfold linearError linearTarget factor target primary w
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add (h.binary k) (h.box k)))
      (h.small.leftover k))) (h.motion k)).trans_eq (by ring))

variable [IsProbabilityMeasure μ] {U η ε : ℝ}

theorem first_pass (ht : Through r G U η ω ε) (k : Grid 4) (hU : 0 < U)
    (hi : |thirdValue r G k 0 (r.logRadius 0)| ≤ U/2*Stable.weight η ω l u (r.logRadius 0))
    (hj : ∀ j < r.k, r.logRadius (j+1) ≤ u → let x := r.logRadius (j+1)
      |thirdValue r G k j x-thirdValue r G k (j+1) x| ≤ ε)
    (hf : ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < u →
      Coarse r G j t z (U/32*Stable.weight η ω l u t)) :
    ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)), t ≤ u →
      |thirdValue r G k j t| ≤ 32*(U/32*Stable.weight η ω l u t)+z^200 := by
  let σ := η+z^200/U
  have hs : η ≤ σ := le_add_of_nonneg_right (by positivity)
  have he : 0 ≤ σ := ht.positive.trans hs
  have hw (t : ℝ) : U*Stable.weight σ ω l u t = U*Stable.weight η ω l u t+z^200 := by
    unfold Stable.weight σ
    field_simp
    ring
  have hh : Stable.Run (thirdValue r G k) r.logRadius r.k U σ ω l u ε := by
    refine ⟨he,hU.le,ht.rate,ht.slow,r.ordered,?_,ht.nonneg,
      ht.amount.trans (mul_le_mul_of_nonneg_left hs (by positivity)),hj,?_⟩
    · intro j h d h₀ hu
      have hv := ht.regular j h
      have hc : Continuous (fun t => gauss G (radiusTime t) (1/2) k) :=
        continuous_iff_continuousAt.mpr fun t => (gauss_half_deriv G t k).continuousAt
      have hy := hc.continuousOn.mul
        ((hv.ratio_cont k (ht.variance j h)).sub (hv.cubic_cont G k))
      refine ⟨hy.mono (Icc_subset_Icc le_rfl h₀.2),?_⟩
      intro t hx
      have hx' : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)) := ⟨hx.1,hx.2.trans_le h₀.2⟩
      have hm := hf j h t hx' (hx.2.trans_le hu)
      have hd := third_derivative hv G k hx' (ht.variance j h t (Ioo_subset_Icc_self hx'))
      refine ⟨(2+arg G (radiusTime t) k)-factor r j t k,
        thirdCost r G k j t-factor r j t k*thirdValue r G k j t,?_,?_,?_⟩
      · convert hd using 1
        ring
      · linarith only [arg_nonneg ht.cube (Mass.pos t) k,abs_le.mp (hm.small.tiny_cost k)]
      have hp := (abs_nonneg _).trans (hm.binary k)
      linarith only [hw t,hm.cost k,hp]
    · linarith only [hw (r.logRadius 0),hi,show 0 ≤ z^200 by positivity]
  intro j hj t hx hu
  linarith only [hh.bound j hj hx hu,hw t]

end Coefficient
end Character
end Critical.TwoLoop.Physical
