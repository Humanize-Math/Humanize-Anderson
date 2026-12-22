import Critical.TangentFlowSpaceHolder
import Critical.TangentFlowJumpTerms

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open MeasureTheory Even Moments
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s b A σ L D : ℝ} {X Y Z : Slot Ω}

set_option maxHeartbeats 365000

structure Reading (μ : Measure Ω) (X : Slot Ω) (L σ : ℝ) : Prop where
  regular : Admissible μ X
  plain : Capped μ 4 X.value L
  tangent : Capped μ 4 X.tangent (L*σ)

structure Step (μ : Measure Ω) (X : Slot Ω) (D σ : ℝ) : Prop where
  plain : Capped μ 2 X.value D
  tangent : Capped μ 2 X.tangent (D*σ)

theorem Step.raw (h : Step μ X D σ) (k : Reading μ Y L σ) :
    ‖pair μ X.value Y.value‖ ≤ 2*D*L :=
  pair_le h.plain (limit k.plain (by decide))

theorem Step.two (h : Step μ X D σ) (k : Reading μ Y L σ) :
    ‖d2 μ X Y‖ ≤ 4*D*L*σ := by
  refine (norm_add_le _ _).trans ((add_le_add
    (pair_le h.tangent (limit k.plain (by decide)))
    (pair_le h.plain (limit k.tangent (by decide)))).trans_eq ?_)
  ring

theorem Step.three (h : Step μ X D σ) (k : Reading μ Y L σ) (l : Reading μ Z L σ) :
    ‖d3 μ X Y Z‖ ≤ 18*D*L^2*σ := by
  have ht {x y z : Random Ω} {a b c : ℝ} (hx : Capped μ 2 x a) (hy : Capped μ 4 y b)
      (hz : Capped μ 4 z c) : ‖triple μ x y z‖ ≤ 6*a*b*c :=
    triple_le hx (limit hy (by decide)) (limit hz (by decide)) (product (n:=2) hy hz)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (ht h.tangent k.plain l.plain) (ht h.plain k.tangent l.plain)))
    (ht h.plain k.plain l.tangent)).trans_eq ?_)
  ring

theorem raw_sub (a : Admissible μ X) (b : Admissible μ Y) (c : Admissible μ Z) :
    pair μ (gapSlot X Y).value Z.value =
      pair μ X.value Z.value - pair μ Y.value Z.value := by
  have ha := a.bounded.integrable (by simp)
  have hb := b.bounded.integrable (by simp)
  have h {f g : Random Ω} (hf : Integrable f μ) (hg : Integrable g μ) :
      avg μ (f-g) = avg μ f - avg μ g := integral_sub hf hg
  simp only [pair,gapSlot,sub_mul,h ha hb,
    h (ha.mul_of_top_left c.bounded) (hb.mul_of_top_left c.bounded)]
  ring

structure Crossing (μ : Measure Ω) (X Y : Slot Ω) (L D σ : ℝ) : Prop where
  before : Reading μ X L σ
  after : Reading μ Y L σ
  step : Step μ (gapSlot Y X) D σ

variable {X' Y' Z' : Slot Ω}

theorem Crossing.raw (a : Crossing μ X X' L D σ) (b : Crossing μ Y Y' L D σ) :
    ‖pair μ X'.value Y'.value - pair μ X.value Y.value‖ ≤ 4*D*L := by
  have hh := (norm_add_le _ _).trans (add_le_add (a.step.raw b.after) (b.step.raw a.before))
  rw [raw_sub a.after.regular a.before.regular b.after.regular,
    raw_sub b.after.regular b.before.regular a.before.regular,
    pair_swap μ Y'.value X.value,pair_swap μ Y.value X.value,sub_add_sub_cancel] at hh
  exact hh.trans_eq (by ring)

theorem Crossing.two (a : Crossing μ X X' L D σ) (b : Crossing μ Y Y' L D σ) :
    ‖d2 μ X' Y' - d2 μ X Y‖ ≤ 8*D*L*σ := by
  have hh := (norm_add_le _ _).trans (add_le_add (a.step.two b.after) (b.step.two a.before))
  rw [a.after.regular.pair_sub a.before.regular b.after.regular,
    b.after.regular.pair_sub b.before.regular a.before.regular,
    d2_swap Y' X,d2_swap Y X,sub_add_sub_cancel] at hh
  exact hh.trans_eq (by ring)

theorem Crossing.three (a : Crossing μ X X' L D σ) (b : Crossing μ Y Y' L D σ)
    (c : Crossing μ Z Z' L D σ) :
    ‖d3 μ X' Y' Z' - d3 μ X Y Z‖ ≤ 54*D*L^2*σ := by
  have hh := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (a.step.three b.after c.after)
      (b.step.three a.before c.after))) (c.step.three a.before b.before))
  rw [a.after.regular.triple_sub a.before.regular b.after.regular c.after.regular,
    b.after.regular.triple_sub b.before.regular a.before.regular c.after.regular,
    c.after.regular.triple_sub c.before.regular a.before.regular b.before.regular,
    d3_swap μ Y' X,d3_swap μ Y X,← d3_cycle μ X Y Z',← d3_cycle μ X Y Z,
    sub_add_sub_cancel,sub_add_sub_cancel] at hh
  exact hh.trans_eq (by ring)

end Critical.Tangent.Cubic.Warm
