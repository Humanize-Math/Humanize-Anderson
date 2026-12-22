import Critical.TransitArcLegOuterBase
import Critical.TransitArcMeanGate

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcMeanRuleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcMeanRuleSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


variable {hr : 0 < r}


variable {D α β : ℝ} {a' : Coordinates.Kinetic}


variable {K δ : ℝ}


structure MeanRule (D β γ K : ℝ) : Prop where
  positive : 0 < γ
  pos : 0 ≤ K
  pass : ∀ {w t N : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → w^2 = t → 4 ≤ N →
    ∀ (hr : 0 < t/512) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {U Q : Ω → Op}
      {a a' : Coordinates.Kinetic}, ‖a‖ ≤ 1/32 → ‖a'‖ ≤ 1/32 → ‖a-a'‖ ≤ (N^4)⁻¹ →
      StronglyMeasurable U → StronglyMeasurable Q → (∀ v, OuterCap hr (U v) w D β) →
      ∀ {x y : UnitTorus} {A : ℝ}, 0 ≤ A → Across μ hr Q x y w γ A →
      EntryPrice μ hr (fun v => switchedPair t a a' U U Q v - Q v) x y (K*A/N^2)

private theorem mean_rule_cost {N F : ℝ} (hn : 4 ≤ N) (ha : 0 ≤ A) (hf : 0 ≤ F)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hd : 0 ≤ D) :
    F*(C*(B/N^2)*D)*A + F*(C*(B/N^2)*D)*((1+F*(C*(B/N^2)*D))*A) ≤
      (F*(C*B*D)*(2+F*(C*B*D)))*A/N^2 := by
  have hh : 1 ≤ N^2 := (by norm_num : (1:ℝ) ≤ 4^2).trans (pow_le_pow_left₀ (by norm_num) hn 2)
  have he := mul_le_mul_of_nonneg_left (div_le_self (by positivity : 0 ≤ B) hh) hc
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hd) hf
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add_left hv (1:ℝ)) ha) (by positivity))).trans_eq ?_
  ring

theorem mean_rule (hd : 0 ≤ D) (hb : 0 < β) : ∃ γ K, MeanRule D β γ K := by
  obtain ⟨B,α,hb',hα,h⟩ := mean_gap
  let γ := min β α/4
  have hg : 0 < γ := by unfold γ; positivity
  have h₀ : 2*(2*γ) ≤ α := by unfold γ; linarith only [min_le_right β α]
  have h₁ : 2*γ ≤ β := by unfold γ; linarith only [min_le_left β α,hb]
  obtain ⟨C,hc,H⟩ := edges (show 0 < 2*γ by positivity)
  obtain ⟨F,hF,hh⟩ := edges hg
  refine ⟨γ,F*(C*B*D)*(2+F*(C*B*D)),hg,by positivity,?_⟩
  intro w t N hw hu hπ ht hn hr Ω _ μ _ U Q a a' hx hy he hU hQ hv x y Z hz hz'
  subst t
  have ht := sq_pos_of_pos hw
  have hx' : ‖a‖ ≤ 1/8 := hx.trans (by norm_num)
  have hy' : ‖a'‖ ≤ 1/8 := hy.trans (by norm_num)
  let f := stripValue (w^2) a - stripValue (w^2) a'
  have hf : Summable f := (stripValue_sum ht hx').sub (stripValue_sum ht hy')
  have hf' := h hw hu hπ hn hy hx he
  have hl : OuterGate hr (fun v => U v * harmonics f) w (C*(B/N^2)*D) γ :=
    ⟨hU.mul stronglyMeasurable_const,fun v =>
      (hv v).right hw (by positivity) h₀ h₁ H (by positivity) hd hf hf'⟩
  have hr' : OuterGate hr (fun v => harmonics f * U v) w (C*(B/N^2)*D) γ :=
    ⟨stronglyMeasurable_const.mul hU,fun v =>
      (hv v).left hw (by positivity) h₀ h₁ H (by positivity) hd hf hf'⟩
  have hl' (v : Ω) : U v*(screen (w^2) a-screen (w^2) a') =
      U v*harmonics f*padded hr 1 := by
    rw [(stripValue_factor ht hx' hr).2,(stripValue_factor ht hy' hr).2,
      ← sub_mul,← mul_assoc,show harmonics f = _ from (barrier_sub ht hx' hy').symm]
    rfl
  have he' (v : Ω) : (screen (w^2) a-screen (w^2) a')*U v =
      padded hr 1*(harmonics f*U v) := by
    rw [(stripValue_factor ht hx' hr).1,(stripValue_factor ht hy' hr).1,
      ← mul_sub,mul_assoc,show harmonics f = _ from (barrier_sub ht hx' hy').symm]
    rfl
  unfold switchedPair
  simp_rw [hl',he']
  exact hl.difference hr' hQ hz' hw hh hz (by positivity) hF (mean_rule_cost hn hz hF hc hb' hd)

end Critical.LinearFlow.Meter
