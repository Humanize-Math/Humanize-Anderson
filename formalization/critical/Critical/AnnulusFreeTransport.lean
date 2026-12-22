import Critical.AnnulusFreeFields

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory PAM4D FixedMass TopologicalSpace
open scoped FixedMass ContinuousMap
local instance whirlMapTransportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

set_option maxHeartbeats 480000


/-- A coupling of the original tapes transporting every deterministic test
through the same isometry. The event of equality can depend on the test. -/
structure Coupling (J : RealTorusL2 →ₗᵢ[ℝ] RealTorusL2) where
  law : Measure ((ℕ → Ω) × (ℕ → Ω))
  left : MeasurePreserving Prod.fst law μ
  right : MeasurePreserving Prod.snd law μ
  test : ∀ i u, ∀ᵐ p ∂law, W.evaluate (J u) (p.2 i) = W.evaluate u (p.1 i)

private theorem noise_pull {Z : Type} [MeasurableSpace Z] {ν : Measure Z}
    {X : Z → Ω} (hx : MeasurePreserving X ν (P : Measure Ω)) (u : RealTorusL2) :
    (⇑(Lp.compMeasurePreservingₗᵢ ℝ X hx (W.linearIsometry u))) =ᵐ[ν]
      fun z => W.evaluate u (X z) :=
  (Lp.coeFn_compMeasurePreserving (W.linearIsometry u) hx).trans
    (hx.quasiMeasurePreserving.ae (W.linearIsometry_coeFn u))

theorem isometric_coupling [SeparableSpace RealTorusL2] [StandardBorelSpace Ω] [Nonempty Ω]
    (J : RealTorusL2 →ₗᵢ[ℝ] RealTorusL2) : Nonempty (Coupling W J) := by
  let T := denseSeq RealTorusL2
  let F (ω : Ω) (i : ℕ) := (W.evaluate (J (T i)) ω : ℂ)
  let G (ω : Ω) (i : ℕ) := (W.evaluate (T i) ω : ℂ)
  have hf : Measurable F := measurable_pi_lambda _ fun i =>
    Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate _)
  have hg : Measurable G := measurable_pi_lambda _ fun i =>
    Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate _)
  have he : (P : Measure Ω).map F = (P : Measure Ω).map G :=
    coordinates hf hg fun s => isometric_tests W (fun i : s => T i) J
  obtain ⟨ν,h₁,h₂,hν⟩ := couple
    (measurable_pi_lambda _ fun i : ℕ => hf.comp (measurable_pi_apply i))
    (measurable_pi_lambda _ fun i : ℕ => hg.comp (measurable_pi_apply i))
    (product_coordinates (fun _ => hf) (fun _ => hg) (fun _ => he))
  refine ⟨ν,h₁,h₂,?_⟩
  intro i
  have hp := (Seed.projection P i).comp h₁
  have hq := (Seed.projection P i).comp h₂
  let L : RealTorusL2 →ₗᵢ[ℝ] Lp ℝ 2 ν :=
    (Lp.compMeasurePreservingₗᵢ ℝ _ hp).comp W.linearIsometry
  let R : RealTorusL2 →ₗᵢ[ℝ] Lp ℝ 2 ν :=
    ((Lp.compMeasurePreservingₗᵢ ℝ _ hq).comp W.linearIsometry).comp J
  have heq : ⇑R = ⇑L := by
    apply (denseRange_denseSeq RealTorusL2).equalizer R.continuous L.continuous
    funext j
    apply Lp.ext
    refine (noise_pull W hq (J (T j))).trans (Filter.EventuallyEq.trans ?_
      (noise_pull W hp (T j)).symm)
    filter_upwards [hν] with p hp'
    exact Complex.ofReal_injective (congrFun (congrFun hp' i) j)
  intro u
  have hu : R u = L u := congrFun heq u
  have hu' : ⇑(R u) =ᵐ[ν] ⇑(L u) := Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 ν => ⇑f) hu)
  exact (noise_pull W hq (J u)).symm.trans (hu'.trans (noise_pull W hp u))

end Critical.Tangent.FreeSum
