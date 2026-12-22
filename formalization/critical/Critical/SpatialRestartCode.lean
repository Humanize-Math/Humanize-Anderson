import Critical.TangentSlotBill
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
namespace Critical.Tangent.Even.Pieces
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance spatialRestartCodeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω Γ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [mΓ : MeasurableSpace Γ]
    {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {ρ a b r e : ℝ} {Y : Γ → (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- A common version of all the conditional means at a fixed window.
Its measurability includes the test index; evaluation at an individual
test is the usual conditional expectation almost surely. -/
theorem conditional_family (U : Set UnitTorus)
    (hy : Measurable (Function.uncurry Y)) (hi : ∀ t, Integrable (Y t) ν₀) :
    ∃ G : Γ → Tape → ℝ, Measurable (Function.uncurry G) ∧ (∀ t, Localized U (G t)) ∧
      ∀ t, G t ∘ project W =ᵐ[ν₀] (ν₀)[Y t | (rawInfo W U).space] := by
  let T := ℕ × RawTest U → ℝ
  let read (p : Γ × (ℕ → Ω)) : Γ × T := (p.1,rawRead W U p.2)
  let m := MeasurableSpace.comap read inferInstance
  have hr : Measurable[m] read := Measurable.of_comap_le le_rfl
  have hf : Measurable[m] (Prod.fst : Γ × (ℕ → Ω) → Γ) := hr.fst
  have hs : @Measurable _ _ m (rawInfo W U).space
      (Prod.snd : Γ × (ℕ → Ω) → (ℕ → Ω)) := by
    refine Measurable.of_comap_le ?_
    change (MeasurableSpace.comap (rawRead W U) _).comap Prod.snd ≤ m
    rw [MeasurableSpace.comap_comp]
    exact hr.snd.comap_le
  let κ := (condExpKernel ν₀ (rawInfo W U).space).comap Prod.snd hs
  have hx : Measurable[m.prod inferInstance]
      (fun z : (Γ × (ℕ → Ω)) × (ℕ → Ω) => Y z.1.1 z.2) :=
    hy.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  have hc : Measurable[m] (fun p : Γ × (ℕ → Ω) => ∫ y, Y p.1 y ∂κ p) :=
    (hx.stronglyMeasurable.integral_kernel_prod_right' (κ:=κ)).measurable
  obtain ⟨f,hf,he⟩ := Measurable.exists_eq_measurable_comp (f:=read) hc
  let tape (w : Tape) (i : ℕ × RawTest U) := w i.1 i.2.val
  have hm : Measurable tape := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i.2.val).comp (measurable_pi_apply i.1)
  refine ⟨fun t z => f (t,tape z),hf.comp (measurable_fst.prodMk (hm.comp measurable_snd)),?_,?_⟩
  · intro t x y h
    exact congrArg (fun w => f (t,w)) (funext fun i => h i.1 i.2.val i.2.property : tape x = tape y)
  intro t
  refine EventuallyEq.trans ?_ (condExp_ae_eq_integral_condExpKernel (rawInfo W U).le (hi t)).symm
  exact .of_forall fun z => (congrFun he (t,z)).symm

end Critical.Tangent.Even.Pieces
