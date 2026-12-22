import Critical.JointCellMixed
import Critical.JointCellIntegration
import Critical.JointCellScalar

/-! Conversion between fixed row moments and the normalized cells. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcEntriesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


variable {V U T : Z → UnitTorusOperator} {hs : 0 < s} {N : ℝ}

theorem meas_kernel (hm : ∀ f, Measurable fun z => V z f)
    (hs : 0 < s) (x y : UnitTorus) :
    Measurable (fun z => physicalHeatSmoothedKernel hs (V z) (x,y)) :=
  (innerSL ℂ (physicalHeatVector hs x)).measurable.comp (hm _)

theorem Entries.mono (h : Entries μ p hs w V A) (hw : 0 < w) (ha : 0 ≤ A) (hab : A ≤ B) :
    Entries μ p hs w V B := by
  intro x y
  have := weight_pos hw x y
  exact (h x y).mono (by positivity) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hab (by positivity)) this.le)

theorem Entries.of_uniform [IsProbabilityMeasure μ] (hw : 0 < w) (ha : 0 ≤ A)
    (hm : ∀ f, Measurable fun z => V z f)
    (h : ∀ z x y, ‖physicalHeatSmoothedKernel hs (V z) (x,y)‖ ≤ weight w x y*(A/w^6)) :
    Entries μ p hs w V A := by
  intro x y
  have := weight_pos hw x y
  let c := weight w x y*(A/w^6)
  have hc : 0 ≤ c := by unfold c; positivity
  have h₀ : Moment μ p (fun _ => c) c := by
    refine ⟨integrable_const _,?_⟩
    simp [abs_of_nonneg hc]
  have h₁ := h₀.dom zero_le_one (meas_kernel hm hs x y).norm (fun z => by
    rw [one_mul,abs_of_nonneg (norm_nonneg _),abs_of_nonneg hc]
    exact h z x y)
  rwa [one_mul] at h₁

theorem Entries.add (h : Entries μ p hs w V A) (h' : Entries μ p hs w U B)
    (hw : 0 < w) (hp : 0 < p) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hm : ∀ f, Measurable fun z => T z f) (he : ∀ z, T z = V z + U z) :
    Entries μ p hs w T (4*(A+B)) := by
  intro x y
  have := weight_pos hw x y
  have hu := Moment.sum hp (by positivity : 0 ≤ weight w x y*(A/w^6))
    (by positivity : 0 ≤ weight w x y*(B/w^6)) (h x y) (h' x y)
    (meas_kernel hm hs x y).norm (fun z => by
      rw [he z]
      simp only [abs_of_nonneg (norm_nonneg _),physicalHeatSmoothedKernel,
        ContinuousLinearMap.add_apply,inner_add_right]
      exact norm_add_le _ _)
  convert hu using 1
  ring

theorem Entries.moments (h : ∀ p : ℕ, 0 < p → Entries μ p hs w V (scalar A N 8 p))
    (hw : 0 < w) (hρ : w ≤ t) (hρ' : t ≤ 2*w)
    (hm : ∀ f, Measurable fun z => V z f) (hn : 1 ≤ N) (ha : 0 ≤ A) :
    Source.Moments μ id (Source.raw hs ∘ V) t N (64*A) 8 := by
  intro x y n hpos
  have ht := hw.trans_le hρ
  have h₀ := weight_pos hw x y
  have h₁ := weight_pos ht x y
  have hh : 0 ≤ scalar A N 8 n := by
    rw [Scale.scalar_eq]
    exact mul_nonneg ha (Scale.scalar_nonneg hn n)
  have hm' : Measurable (envelopeAt (Source.raw hs ∘ V) id t x y) :=
    (Complex.continuous_re.measurable.comp (meas_kernel hm hs x y)).const_mul (t^6*(1+dist x y/t)^16)
  have hp := (h n hpos x y).dom
    (by positivity : 0 ≤ t^6*(1+dist x y/t)^16) hm' (fun z => by
      change |t^6*(1+dist x y/t)^16*(physicalHeatSmoothedKernel hs (V z) (x,y)).re| ≤ _
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^6*(1+dist x y/t)^16),
        abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity))
  refine hp.mono (by positivity) ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (weight_mono hw hρ x y)
    (by positivity : 0 ≤ scalar A N 8 n/w^6)) (by positivity)).trans ?_
  have h₂ : t^6 ≤ 64*w^6 := (pow_le_pow_left₀ ht.le hρ' 6).trans_eq (by rw [mul_pow];norm_num)
  rw [← mul_assoc,mul_assoc (t^6) _ _,weight,physicalNonlinearWeight,
    mul_inv_cancel₀ (by positivity : (1+dist x y/t)^16 ≠ 0),mul_one]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ scalar A N 8 n/w^6)).trans_eq ?_
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity : w^6 ≠ 0)]
  unfold scalar
  ring


end Critical.Shield.Alarm.OffBall.Source.Arc
