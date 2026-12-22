import Critical.TransitArcMotionAverage

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcMotionRuleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcMotionRuleSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


variable {hr : 0 < r}


variable {D α β : ℝ} {a' : Coordinates.Kinetic}


variable {K δ : ℝ}

structure MotionRule (β K : ℝ) : Prop where
  pos : 0 ≤ K
  left :  ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → w^2 = t →
    ∀ (hr : 0 < t/512) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {U Q : Ω → Op}
      {a a' : Coordinates.Kinetic}, ‖a‖ ≤ 1/8 → ‖a'‖ ≤ 1/8 →
      StronglyMeasurable U → StronglyMeasurable Q →
      ∀ {x y : UnitTorus} {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ z l, EntryPrice μ hr Q z l A) →
      (∀ᵐ v ∂μ, MotionRow hr (U v) x w B β) →
      EntryPrice μ hr (fun v => U v * (screen t a-screen t a') * Q v) x y (K*B*A)
  right :  ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → w^2 = t →
    ∀ (hr : 0 < t/512) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {U Q : Ω → Op}
      {a a' : Coordinates.Kinetic}, ‖a‖ ≤ 1/8 → ‖a'‖ ≤ 1/8 →
      StronglyMeasurable U → StronglyMeasurable Q →
      ∀ {x y : UnitTorus} {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ z l, EntryPrice μ hr Q z l A) →
      (∀ᵐ v ∂μ, MotionCol hr (U v) y w B β) →
      EntryPrice μ hr (fun v => Q v * (screen t a-screen t a') * U v) x y (K*B*A)

private theorem free_weight (hw : 0 < w) (hg : 0 < γ) (hA : 0 ≤ A) (x z : UnitTorus) :
    edge γ w x z*A ≤ A :=
  mul_le_of_le_one_left hA (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (div_nonneg dist_nonneg hw.le)))

private theorem split_price (_hw : 0 < w) (c d : ℂ)
    (hc : ‖c‖ ≤ C*A*B/w^4*edge (2*γ) w x y)
    (hd : ‖d‖ ≤ C*A*B/w^4*edge (2*γ) w x y) :
    ‖c-d‖ ≤ ((2*C*A)*B)/w^4*edge (2*γ) w x y := by
  refine (norm_sub_le c d).trans ((add_le_add hc hd).trans_eq ?_)
  ring

theorem motion_rules (hb : 0 < β) : ∃ K, MotionRule β K := by
  obtain ⟨A,α,ha,hα,h⟩ := stripValue_decay
  let γ := min β α/4
  have hg : 0 < γ := by unfold γ; positivity
  have h₀ : 2*(2*γ) ≤ α := by unfold γ; linarith only [min_le_right β α]
  have h₁ : 2*γ ≤ β := by unfold γ; linarith only [min_le_left β α,hb]
  obtain ⟨C,hc,H⟩ := edges (show 0 < 2*γ by positivity)
  obtain ⟨F,hF,hh⟩ := edges hg
  refine ⟨F*(2*C*A),by positivity,?_,?_⟩
  · intro w t hw hu hπ ht hr Ω _ μ _ U Q a a' hx hy hU hQ x y Z B hz hB hq hv
    subst t
    have ht := sq_pos_of_pos hw
    let W := fun v => U v * barrier (w^2) a - U v * barrier (w^2) a'
    have hm : StronglyMeasurable W :=
      (hU.mul stronglyMeasurable_const).sub (hU.mul stronglyMeasurable_const)
    have he (v : Ω) : U v*(screen (w^2) a-screen (w^2) a') = W v*padded hr 1 := by
      rw [mul_sub,(stripValue_factor ht hx hr).2,(stripValue_factor ht hy hr).2]
      unfold W barrier
      rw [sub_mul,mul_assoc,mul_assoc]
    simp_rw [he]
    rw [mul_assoc F]
    refine motion_average_left hm ?_ hQ (fun z => ⟨_,hq z y,free_weight hw hg hz x z⟩)
      hw hh hz (by positivity)
    filter_upwards [hv] with v hv' z
    have h₃ := hv'.right hw (by positivity) h₀ h₁ H ha hB (stripValue_sum ht hx) (h hw hu hπ hx) z
    have h₄ := hv'.right hw (by positivity) h₀ h₁ H ha hB (stripValue_sum ht hy) (h hw hu hπ hy) z
    have hp := split_price hw _ _ h₃ h₄
    simpa only [W,barrier,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right] using hp
  intro w t hw hu hπ ht hr Ω _ μ _ U Q a a' hx hy hU hQ x y Z B hz hB hq hv
  subst t
  have ht := sq_pos_of_pos hw
  let W := fun v => barrier (w^2) a * U v - barrier (w^2) a' * U v
  have hm : StronglyMeasurable W :=
    (stronglyMeasurable_const.mul hU).sub (stronglyMeasurable_const.mul hU)
  have he (v : Ω) : Q v*(screen (w^2) a-screen (w^2) a')*U v = Q v*padded hr 1*W v := by
    rw [mul_assoc,sub_mul,(stripValue_factor ht hx hr).1,(stripValue_factor ht hy hr).1]
    unfold W barrier
    simp only [mul_assoc,mul_sub]
  simp_rw [he]
  rw [mul_assoc F]
  refine motion_average_right hm ?_ hQ (fun z => ⟨_,hq x z,free_weight hw hg hz y z⟩)
    hw hh hz (by positivity)
  filter_upwards [hv] with v hv' z
  have h₃ := hv'.left hw (by positivity) h₀ h₁ H ha hB (stripValue_sum ht hx) (h hw hu hπ hx) z
  have h₄ := hv'.left hw (by positivity) h₀ h₁ H ha hB (stripValue_sum ht hy) (h hw hu hπ hy) z
  have hp := split_price hw _ _ h₃ h₄
  simpa only [W,barrier,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right] using hp

end Critical.LinearFlow.Meter
