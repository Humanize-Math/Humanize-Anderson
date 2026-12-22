import Critical.TangentThirdDrift

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3OutputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3OutputTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Tangent.Cubic (Price weight)
variable {χ : I → I → Ω → ℂ} {K : Op}

def Odd (P : ProbabilityMeasure Ω) (V Q : Ω → Op) :=
  ∀ a b c d r u, τ₃ (P : Measure Ω) (note Q a b) (note V c d) (note V r u) = 0

theorem Network.slot (h : Network P S p L κ) (hv : Wipe P S p U V K A L κ)
    (ht : Leads P S p χ V Q K A L κ) (ho : Odd P V Q) (a b c d r u : I) :
    ‖τ₃ μ (χ a b) (note U c d) (note U r u) - WickSlot P K V Q a b c d r u‖ ≤
      6*tree L κ*A^5*w^2 := by
  obtain ⟨h₁,h₂⟩ := ht a b
  obtain ⟨x,hx⟩ := hv c d
  obtain ⟨y,hy⟩ := hv r u
  have hh := h.fifth h₂ hx hy (ho a b c d r u)
  have he : InFourth P (bridge V Q K a b) := by
    simpa only [add_sub_cancel_left] using h₂.second.sub h₁
  rw [h₂.full.finite.both (hv.finite c d) (hv.finite r u),
    h₁.triple_add he hx.first.finite hy.first.finite,
    triple_swap μ (bridge Q V K a b),triple_tail μ _ (bridge Q V K a b),
    triple_swap μ (bridge V Q K a b),triple_tail μ _ (bridge V Q K a b),
    triple_tail μ _ (bridge V V K c d)] at hh
  exact hh

def assembled (P : ProbabilityMeasure Ω) (U : Ω → Op) (χ : I → I → Ω → ℂ) (k : I) :=
  τ₃ (P : Measure Ω) (χ 0 0) (note U 0 k) (note U k 0) +
  τ₃ (P : Measure Ω) (χ 0 k) (note U 0 0) (note U k 0) +
  τ₃ (P : Measure Ω) (χ k 0) (note U 0 0) (note U 0 k)

theorem Network.output (h : Network P S p L κ) (hv : Wipe P S p U V K A L κ)
    (ht : Leads P S p χ V Q K A L κ) (ho : Odd P V Q)
    (hb : Price (w^2) B (WickLeading P K V Q)) :
    Price (w^2) (B+18*tree L κ*A^5) (assembled P U χ) := by
  have ha := (ht 0 0).2.full.positive
  have hc := tree_nonneg L κ
  have hd := hb.nonnegative
  refine ⟨hb.positive,by positivity,fun k => ?_⟩
  have hslot := h.slot hv ht ho
  have add {a b c d : ℂ} {M N : ℝ} (ha : ‖a-b‖ ≤ M) (hb : ‖c-d‖ ≤ N) :
      ‖a+c-(b+d)‖ ≤ M+N := by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  have hh : ‖assembled P U χ k-WickLeading P K V Q k‖ ≤
      18*tree L κ*A^5*w^2 := by
    exact (add (add (hslot 0 0 0 k k 0) (hslot 0 k 0 0 k 0)) (hslot k 0 0 0 0 k)).trans_eq (by ring)
  have he : w^2 ≤ Tangent.Cubic.weight (w^2) k :=
    Tangent.Cubic.warm_small (sq_nonneg _) k
  have hi (a b : ℂ) : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (a-b) b
  exact (hi _ _).trans ((add_le_add
    (hh.trans (mul_le_mul_of_nonneg_left he (by positivity))) (hb.bound k)).trans_eq (by ring))

end Residual
end Critical.Trajectory.FirstContact.Outer
