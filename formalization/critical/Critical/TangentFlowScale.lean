import Critical.TangentFlowDifference


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Physical (bowl diff matrix)
open TwoLoop.Return.Difference.Fourth (remainder Estimate)
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

/-! Three measurements at each logarithmic radius. The scalar term
carries the inverse squared radius, the quadratic term is unscaled and
the fourth-order remainder carries the squared radius. -/
structure Variation (f : F) (s t C : ℝ) : Prop where
  positive : 0 ≤ C
  scalar : s * |f 0| ≤ C
  matrix : ‖project f‖ ≤ C
  fourth : Estimate f (t*C)

namespace Variation
variable {r : ℝ}

theorem add (h : Variation f s t A) (p : Variation g s t B) (hs : 0 ≤ s) :
    Variation (f+g) s t (A+B) := by
  refine ⟨add_nonneg h.positive p.positive,?_,?_,?_⟩
  · rw [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hs).trans
      ((mul_add _ _ _).le.trans (add_le_add h.scalar p.scalar))
  · rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add h.matrix p.matrix)
  rw [mul_add]
  exact h.fourth.add p.fourth

theorem shrink (h : Variation f A B C) (hs : s ≤ A) (ht : B ≤ t) :
    Variation f s t C :=
  ⟨h.positive,(mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans h.scalar,h.matrix,
    h.fourth.weaken (mul_le_mul_of_nonneg_right ht h.positive)⟩

theorem weaken (h : Variation f A B C) (hp : C ≤ D) (hb : 0 ≤ B) :
    Variation f A B D :=
  ⟨h.positive.trans hp,h.scalar.trans hp,h.matrix.trans hp,
    h.fourth.weaken (mul_le_mul_of_nonneg_left hp hb)⟩

theorem integrate {V : ℝ → F} (hs : s ≤ t) (ha : 0 < A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hu : ∀ x ∈ Icc s t, ∀ k, HasDerivAt (fun y => U y k) (V x k) x)
    (hv : ∀ x ∈ Icc s t, Variation (V x) A B C) :
    Variation (U t-U s) A B ((t-s)*C) := by
  have hh := sub_nonneg.mpr hs
  refine ⟨mul_nonneg hh hc,?_,?_,⟨by positivity,?_⟩⟩
  · have hh := real_mvt (u:=fun x => U x 0) (v:=fun x => V x 0) (C:=C/A)
      hs (fun x hx => hu x hx 0) (fun x hx => by
        rw [Real.norm_eq_abs,le_div_iff₀ ha,mul_comm]
        exact (hv x hx).scalar)
    rw [Pi.sub_apply,← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hh ha.le).trans_eq ?_
    field_simp
    ring
  · rw [map_sub]
    exact (real_mvt (u:=fun x => project (U x)) (v:=fun x => project (V x)) hs
      (fun x hx => projected_deriv (hu x hx)) (fun x hx => (hv x hx).matrix)).trans_eq
        (mul_comm _ _)
  intro k
  rw [remainder_sub,← Real.norm_eq_abs]
  exact (real_mvt (u:=fun x => remainder (U x) k) (v:=fun x => remainder (V x) k)
    hs (fun x hx => remainder_deriv (hu x hx) k)
    (C:=B*C*(1+frequency k)^2) (fun x hx => by
      rw [Real.norm_eq_abs]
      exact (hv x hx).fourth.test k)).trans_eq (by ring)

end Variation


end Critical.Tangent.Cubic
