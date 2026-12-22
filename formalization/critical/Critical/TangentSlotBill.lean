import Critical.TangentSlotAvg

noncomputable section
namespace Critical.Tangent.Even.Pieces
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance slotBillUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r : ℝ} {Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem code_local {U : Set UnitTorus} (h : Measurable[(rawInfo W U).space] Y) :
    ∃ Z : Tape → ℝ, Measurable Z ∧ Localized U Z ∧ Y = Z ∘ project W := by
  obtain ⟨f,hf,he⟩ := Measurable.exists_eq_measurable_comp (f := rawRead W U) h
  let read (w : Tape) (i : ℕ × RawTest U) := w i.1 i.2.val
  refine ⟨f ∘ read, hf.comp (measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i.2.val).comp (measurable_pi_apply i.1)),?_,he⟩
  intro x y he
  exact congrArg f (funext fun i => he i.1 i.2.val i.2.property : read x = read y)

theorem code_bound {Z : Tape → ℝ} {n : ℕ} (hm : Measurable Z)
    (h : Bound ν₀ n (Z ∘ project W) a) : Bound (tapeLaw W) n Z a := by
  refine ⟨h.pos,hm.aestronglyMeasurable,?_⟩
  rw [← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (project_law W)]
  exact h.upper

variable [StandardBorelSpace Ω]

/-- Retain all white noise inside a spatial window at every level. -/
def twins (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (U : Set UnitTorus) := Twin.law ν₀ (rawInfo W U).le

instance twinsProbability (U : Set UnitTorus) : IsProbabilityMeasure (twins W U) :=
  Twin.lawProbability _ _

theorem twins_agree {U : Set UnitTorus} {f : RealTorusL2} (j : ℕ)
    (hf : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ U → f x = 0) :
    ∀ᵐ z ∂twins W U, W.evaluate f (z.1 j) = W.evaluate f (z.2 j) :=
  Twin.same _ _ (raw_test_measurable W j hf)

/-- Recover the local decomposition directly on the original samples.
The conditional average lives on the raw Gaussian tape, and the difference
is paid only once, on the given probability space. -/
theorem local_bill {x : UnitTorus}
    (ha : Bound ν₀ 128 Y a) (hb : Bound ν₀ 256 Y b)
    (hr : Bound (twins W (Metric.closedBall x ρ)) 128 (fun z => Y z.1 - Y z.2) r) :
    Bill W ρ a b r 1 Y := by
  let m := rawInfo W (Metric.closedBall x ρ)
  have he := Twin.residual (hm := m.le) hr (by decide) (ha.integral (by decide))
  have hs : Measurable[m.space] ((ν₀)[Y | m.space]) := stronglyMeasurable_condExp.measurable
  obtain ⟨Z,hZ,hz,heq⟩ := code_local (W := W) (U := Metric.closedBall x ρ) hs
  have ha' := Twin.saved ha (by decide) m.le
  have hb' := Twin.saved hb (by decide) m.le
  rw [heq] at ha' hb' he
  unfold Bill
  simp only [one_mul]
  refine ⟨Z,_,RawMajor.single hZ hZ hz (code_bound hZ ha') (code_bound hZ hb') ?_,he,?_⟩
  · simp only [sub_self]
    exact Bound.zero.mono hr.pos
  · filter_upwards with z
    simpa only [Function.comp_apply,add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right] using
      norm_add_le (Z (project W z)) (Y z - Z (project W z))

end Critical.Tangent.Even.Pieces

