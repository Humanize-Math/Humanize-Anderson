import Critical.TangentThirdCollect

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3IdentityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3IdentityTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Tangent.Cubic (triple_swap triple_tail)
variable {U V Q : Ω → ℂ}

theorem InFourth.neg (h : InFourth P X) : InFourth P (-X) := by
  obtain ⟨A,h⟩ := h
  exact ⟨A,h.lower,h.meas.neg,by simpa only [Pi.neg_apply,norm_neg] using h.energy⟩

theorem InFourth.sub (h : InFourth P X) (k : InFourth P Y) : InFourth P (X-Y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem InFourth.triple_mid (h : InFourth P Y) (k : InFourth P G)
    (hx : InFourth P X) (hz : InFourth P Z) :
    τ₃ μ X (Y-G) Z = τ₃ μ X Y Z - τ₃ μ X G Z := by
  rw [triple_swap,h.triple_sub k hx hz,triple_swap μ Y,triple_swap μ G]

theorem InFourth.triple_end (h : InFourth P Z) (k : InFourth P J)
    (hx : InFourth P X) (hy : InFourth P Y) :
    τ₃ μ X Y (Z-J) = τ₃ μ X Y Z - τ₃ μ X Y J := by
  rw [triple_tail,h.triple_mid k hx hy,triple_tail μ X Z,triple_tail μ X J]

/-- Cubic Wick truncation. F,G,J are the linear parts, U,V,Q the quadratic
parts. All six remaining terms have degree at least five. -/
theorem six_terms (hx : InFourth P X) (hy : InFourth P Y) (hz : InFourth P Z)
    (hf : InFourth P F) (hg : InFourth P G) (hj : InFourth P J)
    (hu : InFourth P U) (hv : InFourth P V) (hq : InFourth P Q) :
    τ₃ μ X Y Z - (τ₃ μ F G J+τ₃ μ U G J+τ₃ μ F V J+τ₃ μ F G Q) =
      τ₃ μ (X-F-U) G J + τ₃ μ F (Y-G-V) J + τ₃ μ F G (Z-J-Q) +
      τ₃ μ (X-F) (Y-G) Z + τ₃ μ (X-F) G (Z-J) + τ₃ μ F (Y-G) (Z-J) := by
  rw [(hx.sub hf).triple_sub hu hg hj,(hy.sub hg).triple_mid hv hf hj,
    (hz.sub hj).triple_end hq hf hg,hx.triple_sub hf (hy.sub hg) hz,
    hx.triple_sub hf hg (hz.sub hj),hy.triple_mid hg hf (hz.sub hj)]
  simp only [hx.triple_sub hf hg hj,hy.triple_mid hg hf hj,hz.triple_end hj hf hg,
    hy.triple_mid hg hx hz,hy.triple_mid hg hf hz,hz.triple_end hj hx hg,
    hz.triple_end hj hf hy]
  abel

end Residual
end Critical.Trajectory.FirstContact.Outer
