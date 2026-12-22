import Critical.SeedNoise
import Critical.AnnulusFreeJointShift

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass ContinuousMap
local instance whirlMapShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

set_option maxHeartbeats 480000

theorem product_coordinates {D : Type} [MeasurableSpace D] {X Y : ℕ → Ω → D}
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i))
    (h : ∀ i, (P : Measure Ω).map (X i) = (P : Measure Ω).map (Y i)) :
    (μ).map (fun ω i => X i (ω i)) = (μ).map (fun ω i => Y i (ω i)) := by
  refine coordinates (measurable_pi_lambda _ fun i => (hx i).comp (measurable_pi_apply i))
    (measurable_pi_lambda _ fun i => (hy i).comp (measurable_pi_apply i)) ?_
  intro s
  let f (i : s) (ω : ℕ → Ω) := ω i
  have hf : iIndepFun f μ := (Seed.projections_independent P).precomp Subtype.val_injective
  let F (i : s) := X i ∘ f i
  let G (i : s) := Y i ∘ f i
  have hF (i : s) : Measurable (F i) := (hx i).comp (measurable_pi_apply _)
  have hG (i : s) : Measurable (G i) := (hy i).comp (measurable_pi_apply _)
  have h₁ : iIndepFun F μ := hf.comp (fun i => X i) (fun i => hx i)
  have h₂ : iIndepFun G μ := hf.comp (fun i => Y i) (fun i => hy i)
  change (μ).map (fun ω i => F i ω) = (μ).map (fun ω i => G i ω)
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hF i).aemeasurable)).mp h₁,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hG i).aemeasurable)).mp h₂]
  have he (i : s) : (μ).map (F i) = (μ).map (G i) := by
    unfold F G f
    rw [← Measure.map_map (hx _) (Seed.projection P i).measurable,
      ← Measure.map_map (hy _) (Seed.projection P i).measurable,
      (Seed.projection P i).map_eq,h]
  simp_rw [he]

/-- Every realization in this coupling carries all length scales simultaneously,
including a sequence of cutoffs approaching the derivative point. -/
theorem translated_fields [StandardBorelSpace Ω] [Nonempty Ω]
    (ψ : ℕ → ℕ → UnitTorusMollifier) {ε : ℕ → ℕ → ℝ} (he : ∀ i n, 0 < ε i n)
    (z : UnitTorus) :
    ∃ ν : Measure ((ℕ → Ω) × (ℕ → Ω)), MeasurePreserving Prod.fst ν μ ∧
      MeasurePreserving Prod.snd ν μ ∧ ∀ᵐ p ∂ν, ∀ i n,
        (ψ i n).sample W (ε i n) (p.2 i) =
          ((ψ i n).sample W (ε i n) (p.1 i)).comp
            ⟨(· - z),continuous_id.sub continuous_const⟩ := by
  let T := TopologicalSpace.denseSeq UnitTorus
  let F (i : ℕ) (u : UnitTorus) (ω : Ω) (k : ℕ × ℕ) :=
    (ψ i k.1).sample W (ε i k.1) ω (T k.2 - u)
  have hm (i u) : Measurable (F i u) := by
    refine measurable_pi_lambda _ fun k => ?_
    exact (continuous_eval.comp (continuous_id.prodMk
      (continuous_const (y := T k.2 - u)))).measurable.comp ((ψ i k.1).measurable_sample W _)
  have hl (i) : (P : Measure Ω).map (F i 0) = (P : Measure Ω).map (F i z) := by
    simp only [F,sub_zero]
    exact shifted_coordinates W (ψ i) (he i) z
  have ha (u) : Measurable (fun (ω : ℕ → Ω) i => F i u (ω i)) :=
    measurable_pi_lambda _ fun i => (hm i u).comp (measurable_pi_apply i)
  obtain ⟨ν,h₁,h₂,hν⟩ := couple (ha 0) (ha z)
    (product_coordinates (fun i => hm i 0) (fun i => hm i z) hl)
  refine ⟨ν,h₁,h₂,?_⟩
  filter_upwards [hν] with p hp
  intro i n
  apply ContinuousMap.coe_injective
  apply (TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer
    (ContinuousMap.continuous _) (ContinuousMap.continuous _)
  funext k
  simpa only [F,sub_zero,Function.comp_apply,ContinuousMap.comp_apply] using
    congrFun (congrFun hp i) (n,k)

end Critical.Tangent.FreeSum
