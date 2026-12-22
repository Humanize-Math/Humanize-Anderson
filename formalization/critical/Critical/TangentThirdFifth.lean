import Critical.TangentThirdIdentity
import Critical.TangentThirdCells

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3FifthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3FifthTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

variable {p : Seed.Cover w} {U V Q : Ω → ℂ}

structure Network (P : ProbabilityMeasure Ω) (T : Ω → Tape j) (p : Seed.Cover w)
    (L κ : ℝ) : Prop where
  pos : 0 < w
  small : w ≤ 1
  rate : 0 < κ
  separate : ∃ D, 0 < D ∧ 132*D ≤ L ∧ ThreeTape P T (D*w)

def tree (L κ : ℝ) := 84*row L (4*κ/11)^5

theorem tree_nonneg (L κ : ℝ) : 0 ≤ tree L κ := by
  have hh := row_nn L (4*κ/11)
  unfold tree
  positivity

theorem Network.three (h : Network P S p L κ) (hx : Grouped P S p X A L κ)
    (hy : Grouped P S p Y B L κ) (hz : Grouped P S p Z C L κ) :
    ‖τ₃ μ X Y Z‖ ≤ tree L κ*(A*B*C)*w^2 := by
  obtain ⟨_,hd,hl,hs⟩ := h.separate
  exact (hx.total hy hz h.pos h.small hd hl h.rate hs).trans_eq (by unfold tree;ring)

structure Witnesses (P : ProbabilityMeasure Ω) (T : Ω → Tape j) (p : Seed.Cover w)
    (X F U : Ω → ℂ) (A L κ : ℝ) : Prop where
  full : Grouped P T p X A L κ
  first : Grouped P T p F A L κ
  extra : Grouped P T p (X-F) (A^2) L κ
  waste : Grouped P T p (X-F-U) (A^3) L κ

theorem Witnesses.second (h : Witnesses P S p X F U A L κ) : InFourth P U := by
  simpa only [sub_sub_cancel] using h.extra.finite.sub h.waste.finite

theorem Network.fifth (h : Network P S p L κ)
    (hx : Witnesses P S p X F U A L κ)
    (hy : Witnesses P S p Y G V A L κ)
    (hz : Witnesses P S p Z J Q A L κ) (ho : τ₃ μ F G J = 0) :
    ‖τ₃ μ X Y Z - (τ₃ μ U G J+τ₃ μ F V J+τ₃ μ F G Q)‖ ≤
      6*tree L κ*A^5*w^2 := by
  have h₀ := six_terms hx.full.finite hy.full.finite hz.full.finite
    hx.first.finite hy.first.finite hz.first.finite hx.second hy.second hz.second
  rw [ho,zero_add] at h₀
  rw [h₀]
  have add {a b : ℂ} {c d : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ d) :
      ‖a+b‖ ≤ c+d := (norm_add_le a b).trans (add_le_add ha hb)
  refine (add (add (add (add (add
    (h.three hx.waste hy.first hz.first)
    (h.three hx.first hy.waste hz.first))
    (h.three hx.first hy.first hz.waste))
    (h.three hx.extra hy.extra hz.full))
    (h.three hx.extra hy.first hz.extra))
    (h.three hx.first hy.extra hz.extra)).trans_eq (by ring)

end Residual
end Critical.Trajectory.FirstContact.Outer
