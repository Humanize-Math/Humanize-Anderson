import Critical.AnnulusMovingIntegral

/-! Simultaneous realizations of all centered energy packets. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularMovingVersionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance AnnulusMovingVersionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance AnnulusMovingVersionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


variable {Γ : Type} [MeasurableSpace Γ]


variable {a : Fin n → Channel} {k : Γ → RealTorusL2 →ₗᵢ[ℝ] Directions n}
    [StandardBorelSpace Ω] [Nonempty Ω]


theorem Moving.versions (e : Moving k) {F : Γ → Bundle a → ℝ}
    (hf : Measurable (Function.uncurry F))
    (hi : ∀ t, Integrable (fun z => F t (localField W a (k t) z)^2) ν₀)
    (hc : ∀ t, (∫ z, F t (localField W a (k t) z) ∂(Seed.product P : Measure (ℕ → Ω))) = 0) :
    ∃ (Y : Γ → (ℕ → Ω) → ℝ) (U : Γ → (ℕ → Ω) → Directions n),
      Measurable (Function.uncurry Y) ∧ StronglyMeasurable (Function.uncurry U) ∧
        ∀ t, Nonempty (Packet W a (k t) (Y t) (U t)) ∧
          Y t =ᵐ[ν₀] fun z => F t (localField W a (k t) z) := by
  letI : MeasurableSpace (Directions n) := borel _
  letI : BorelSpace (Directions n) := ⟨rfl⟩
  obtain ⟨V,hV,he⟩ := e.field W a
  let Y (t : Γ) (z : ℕ → Ω) := F t (V (t,z))
  have hm : Measurable (Function.uncurry Y) := hf.comp (measurable_fst.prodMk hV)
  have hy (t) : Y t =ᵐ[ν₀] fun z => F t (localField W a (k t) z) :=
    (he t).mono fun _ hz => congrArg (F t) hz
  have hs (t) : Integrable (fun z => Y t z^2) ν₀ :=
    (hi t).congr ((hy t).symm.mono fun _ hz => congrArg (· ^2) hz)
  have hg (t) : Measurable (F t) := hf.comp (measurable_const.prodMk measurable_id)
  obtain ⟨U,hU,hu⟩ := joint_sections (P:=ν₀)
    (fun t => primitive W a (k t) (F t)) (fun L =>
      ⟨fun p => integralSample W (fun z => V (p.1,z)) (F p.1) (project (k p.1) (L.adjoint 1)) p.2,
        integralSample_measurable W (a:=a) hV hf (e (L.adjoint 1)),
        fun t => integralSample_ae W (a:=a) (X:=fun z => V (t,z)) (j:=k t) (he t)
          (hg t) (hs t) L⟩)
  refine ⟨Y,fun t z => U (t,z),hm,hU.stronglyMeasurable,fun t => ⟨⟨?_⟩,hy t⟩⟩
  exact ⟨F t,hy t,hg t,hm.comp (measurable_const.prodMk measurable_id),hs t,
    (integral_congr_ae (hy t)).trans (hc t),hu t⟩

end Channel
end Critical.Tangent.Cylindrical

