import PaperAlignment.ShapeBubbleMesh

/-! The two deterministic mesh budgets, with a factor 1/steps on
each piece. No comparison of random laws enters this statement. -/
noncomputable section
namespace Critical.Shape.Mesh
open Filter MeasureTheory Set PAM4D FixedMass Modes
open TwoLoop.Return TwoLoop.Return.FinitePart TwoLoop.Return.FinitePart.Mixing
open scoped Topology ContDiff
set_option maxHeartbeats 650000
variable (m n : UnitTorusMollifier) (a : Mesh)

def knot (l : ℕ) := (l:ℝ) / a.steps

def connects (L ℓ E R : ℝ) (l : ℕ) : Prop :=
  ∃ (g : ℝ → KineticMatrix) (p : ℝ → ℝ),
    Motion m n L ℓ E (a.knot l) (a.knot (l+1)) g p ∧
    (∀ t ∈ Ioo (a.knot l) (a.knot (l+1)), p t ≤ R) ∧
    g (a.knot l) = (a.p l).G ∧ g (a.knot (l+1)) = (a.p (l+1)).G ∧
    p (a.knot l) = charge (a.p l).i ∧ p (a.knot (l+1)) = charge (a.p (l+1)).i

theorem knot_gap (l : ℕ) : a.knot (l+1) - a.knot l = 1/a.steps := by
  rw [knot,knot,Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left]

theorem mesh_budget :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ℓ : ℝ in atTop, ∀ L ≥ ℓ^2, ∀ E ≥ 0, ∀ R : ℝ, ∀ a : Mesh,
      (∀ l < a.steps, a.connects m n L ℓ E R l) →
      (∀ l < a.steps, |a.total m n (l+1) - a.total m n l| ≤
        (K/ℓ^2 + 10*E/d₀)/a.steps) ∧
      (∀ l < a.steps, ∀ i j, |(a.p (l+1)).G i j - (a.p l).G i j| ≤ R*(8+E)/a.steps) := by
  obtain ⟨K,hK,h⟩ := piece_speed m n
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop (4:ℝ)] with ℓ hh hℓ L hL E hE R a ha
  constructor
  · intro l hl
    obtain ⟨g,p,hm,_,hg,hg',hp,hp'⟩ := ha l hl
    have hz := hh L hL E _ _ g p hm
    rw [hg,hg',hp,hp',knot_gap,mul_one_div] at hz
    rw [mesh_total m n a hm.right,mesh_total m n a hm.left]
    exact hz
  · intro l hl i j
    obtain ⟨g,p,hm,hu,hg,hg',_,_⟩ := ha l hl
    have hz := matrix_piece m n hm hℓ hE hu i j
    rw [hg,hg',knot_gap,mul_one_div] at hz
    exact hz

end Critical.Shape.Mesh
end
