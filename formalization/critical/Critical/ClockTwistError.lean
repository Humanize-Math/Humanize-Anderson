import Critical.ClockTwistSlot

/-! The three physical pair projections reduce to the same pointwise centered tree estimate. -/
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



namespace Triple


structure Trees (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t A : ℝ) : Prop where
  zero : ∀ k, Remainder G (radiusTime t) (B r j G t) (face r j t k) k 0 (3/2)
    (Stable.damp G k t) (A*radiusTime t*(1+axisValue G k)/1000000)
  diagonal : ∀ k, Remainder G (radiusTime t) (B r j G t) (mixed r j t k) k 0 1
    (Stable.damp G k t) (A*radiusTime t*(1+axisValue G k)/1000000)
  axis : ∀ k i l, Remainder G (radiusTime t) (B r j G t) (angular r j t (direction i l) k)
    (direction i l) k (3/2) (Stable.damp G k t) (A*radiusTime t/1000000)

variable {A : ℝ}
omit [IsProbabilityMeasure μ] in
theorem weight (hG : matrixCube G (1/8)) (k : Grid 4) (t : ℝ) :
    |Stable.damp G k t| ≤ 1 := by
  rw [Stable.damp,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  linarith only [arg_nonneg hG (Mass.pos t) k]

omit [IsProbabilityMeasure μ] in
theorem scalar_cost {F : Grid 4 → ℝ} {a b X : ℝ} {k : Grid 4} (h : Rule G (radiusTime t) d)
    (hh : testSum G (radiusTime t) b F X) (ha : |a| ≤ 2)
    (hb : 1000000000000*|b| *d ≤ A)
    (he : Remainder G (radiusTime t) b F k 0 a (Stable.damp G k t)
      (A*radiusTime t*(1+axisValue G k)/1000000)) :
    |Diagonal.readAt G t k (X-b*κ*Twist.target G (radiusTime t) k 0 a)| ≤ A/200 := by
  have ht := Mass.pos t
  have hd := h.step
  have hA : 0 ≤ A := le_trans (by positivity) hb
  have hk : 0 ≤ axisValue G k := form_nonneg h.wide _
  have hx := he.price h hh ha (weight h.wide k t) (by positivity)
  rw [Diagonal.readAt,Stable.seminorm,abs_div,abs_div,abs_of_pos ht,
    abs_of_pos (by positivity : 0 < 1+axisValue G k),div_le_iff₀ (by positivity),div_le_iff₀ ht]
  apply hx.trans
  rw [show arg G (radiusTime t) k = radiusTime t*axisValue G k from rfl]
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ radiusTime t*axisValue G k by positivity),
    show 0 ≤ A*radiusTime t by positivity,show 0 ≤ A*radiusTime t*axisValue G k by positivity]

variable (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
  (hs : Stationary μ (r.field j t) t)
  (ha : v.p.a.ω = matrixSymbol G) (hp : 0 < r.profile j t)
  (h : Rule G (radiusTime t) d) (hb : 1000000000000*|B r j G t| *d ≤ A)
  (hh : Trees r G j t A)
include hi hs ha hp h hb hh

theorem scalar (k : Grid 4) :
    |pointPair G t k (triangleError r G j t)| ≤ A/200 := by
  have hu := scalar_cost h (face_sum hi hs ha h.positive hp k) (by norm_num [abs_le]) hb (hh.zero k)
  rw [Twist.zero_target] at hu
  exact hu

theorem diagonal_cost (k : Grid 4) :
    |Diagonal.readAt G t k (Diagonal.triangles r G j t k)| ≤ A/200 := by
  have hu := scalar_cost h (mixed_sum hi hs ha h.positive hp k) (by norm_num [abs_le]) hb (hh.diagonal k)
  rw [Twist.mixed_target] at hu
  exact hu

theorem angle (k : Grid 4) (i l : Fin 4) :
    |pointAxis G t (direction i l) k (triangleError r G j t)| ≤ A/200 := by
  let m := direction i l
  have ht := Mass.pos t
  have hd := h.step
  have hA : 0 ≤ A := le_trans (by positivity) hb
  have he := (hh.axis k i l).price h (angular_sum hi hs ha h.positive hp m k)
    (by norm_num [abs_le]) (weight h.wide k t) (by positivity)
  rw [Twist.angular_target] at he
  let f := triangleError r G j t
  have hx : (f m k+f (-m) k)/2-f 0 k =
      (triangle r j t m k+triangle r j t (-m) k)/2-triangle r j t 0 k -
      B r j G t*κ*((triangleShape G (radiusTime t) m k+triangleShape G (radiusTime t) (-m) k)/2-
        triangleShape G (radiusTime t) 0 k) := by
    unfold f triangleError
    ring
  change |Stable.seminorm G k t ((f m k + f (-m) k)/2-f 0 k)| ≤ _
  rw [hx,Stable.seminorm,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply he.trans
  have hm : axisValue G (direction i l) ≤ 256 := by
    unfold axisValue
    linarith only [(h.wide.elliptic (periodicFrequency 1 (direction i l))).2,direction_bound i l]
  rw [show arg G (radiusTime t) (direction i l) = radiusTime t*axisValue G (direction i l) from rfl]
  linarith only [mul_le_mul_of_nonneg_right hb ht.le, mul_le_mul_of_nonneg_left hm
    (show 0 ≤ |B r j G t| *d*radiusTime t by positivity),mul_nonneg hA ht.le]

end Triple
end Character
end Critical.TwoLoop.Physical
