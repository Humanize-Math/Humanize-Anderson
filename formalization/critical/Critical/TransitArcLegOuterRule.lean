import Critical.TransitArcLegOuterBase
import Critical.TransitArcLegOuterCross

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcLegOuterRuleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegOuterRuleSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


variable {hr : 0 < r}


variable {D α β : ℝ} {a' : Coordinates.Kinetic}


variable {K δ : ℝ}

structure OuterRule (D β γ K : ℝ) : Prop where
  positive : 0 < γ
  pos : 0 ≤ K
  pass : ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → w^2 = t →
    ∀ (hr : 0 < t/512) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {U V Q : Ω → Op}
      {a a' : Coordinates.Kinetic}, ‖a‖ ≤ 1/8 → ‖a'‖ ≤ 1/8 →
      StronglyMeasurable U → StronglyMeasurable V → StronglyMeasurable Q →
      (∀ v, OuterCap hr (U v) w D β) → (∀ v, OuterCap hr (V v) w D β) →
      ∀ {x y : UnitTorus} {A : ℝ}, 0 ≤ A → Across μ hr Q x y w γ A →
      EntryPrice μ hr (switchedPair t a a' U V Q) x y (K*A)

theorem outer_rule (hd : 0 ≤ D) (hb : 0 < β) : ∃ γ K, OuterRule D β γ K := by
  obtain ⟨A,α,ha,hα,h⟩ := stripValue_decay
  let γ := min β α/4
  have hg : 0 < γ := by unfold γ; positivity
  have h₀ : 2*(2*γ) ≤ α := by unfold γ; linarith only [min_le_right β α]
  have h₁ : 2*γ ≤ β := by unfold γ; linarith only [min_le_left β α,hb]
  obtain ⟨C,hc,H⟩ := edges (show 0 < 2*γ by positivity)
  obtain ⟨F,hF,hh⟩ := edges hg
  refine ⟨γ,(1+F*(C*A*D+C*A*D))^2,hg,sq_nonneg _,?_⟩
  intro w t hw hu hπ ht hr Ω _ μ _ U V Q a a' hx hy hU hV hQ hv hv' x y Z hz hz'
  subst t
  have ht := sq_pos_of_pos hw
  have hl {u : Coordinates.Kinetic} (hu' : ‖u‖ ≤ 1/8) :=
    barrier_left hw hg h₀ h₁ H ha hd ht hu' (h hw hu hπ hu') hU hv
  have hr' {u : Coordinates.Kinetic} (hu' : ‖u‖ ≤ 1/8) :=
    barrier_right hw hg h₀ h₁ H ha hd ht hu' (h hw hu hπ hu') hV hv'
  exact across_barriers ht hx hy ((hl hx).sub (hl hy)) ((hr' hx).sub (hr' hy)) hQ hz'
    hw hh hz (by positivity) hF

end Critical.LinearFlow.Meter
