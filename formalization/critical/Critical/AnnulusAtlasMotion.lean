import Critical.AnnulusAtlasRead

/-! Joint realization of the localized centered test and its angular derivative. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annularAtlasMotionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularAtlasMotionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Readings

variable (v : Readings a Γ I A) (d : Stencil Γ I n A)

structure Realization (v : Readings a Γ I A) (d : Stencil Γ I n A) where
  Y : I → Γ → (ℕ → Ω) → ℝ
  U : I → Γ → (ℕ → Ω) → Directions n
  tested : ∀ i, Measurable (Function.uncurry (Y i))
  moved : ∀ i, StronglyMeasurable (Function.uncurry (U i))
  local_test : ∀ i t, Y i t =ᵐ[(Seed.product P : Measure (ℕ → Ω))]
    fun z => v.F W d i t (Raw.localField W a (d.region i t) z)
  identity : ∀ i t, U i t =ᵐ[(Seed.product P : Measure (ℕ → Ω))]
    Raw.primitive W a (d.region i t) (v.F W d i t)

private theorem realize_one {k : Γ → RealTorusL2 →ₗᵢ[ℝ] Directions n}
    (e : Moving k) {F : Γ → Tape a → ℝ} (hf : Measurable (Function.uncurry F))
    (hi : ∀ t, Integrable (fun z => F t (Raw.localField W a (k t) z)^2) ν₀) :
    ∃ (Y : Γ → (ℕ → Ω) → ℝ) (U : Γ → (ℕ → Ω) → Directions n),
      Measurable (Function.uncurry Y) ∧ StronglyMeasurable (Function.uncurry U) ∧
        ∀ t, (Y t =ᵐ[ν₀] fun z => F t (Raw.localField W a (k t) z)) ∧
          U t =ᵐ[ν₀] Raw.primitive W a (k t) (F t) := by
  letI : MeasurableSpace (Directions n) := borel _
  letI : BorelSpace (Directions n) := ⟨rfl⟩
  obtain ⟨V,hV,he⟩ := moving_field W e a
  let Y (t : Γ) (z : ℕ → Ω) := F t (V (t,z))
  have hm : Measurable (Function.uncurry Y) := hf.comp (measurable_fst.prodMk hV)
  have hy (t) : Y t =ᵐ[ν₀] fun z => F t (Raw.localField W a (k t) z) :=
    (he t).mono fun _ hz => congrArg (F t) hz
  have hs (t) : Integrable (fun z => Y t z^2) ν₀ :=
    (hi t).congr ((hy t).symm.mono fun _ hz => congrArg (· ^2) hz)
  have hg (t) : Measurable (F t) := hf.comp (measurable_const.prodMk measurable_id)
  obtain ⟨U,hU,hu⟩ := joint_sections (P:=ν₀)
    (fun t => Raw.primitive W a (k t) (F t)) (fun L =>
      ⟨fun p => Raw.integralSample W (fun z => V (p.1,z)) (F p.1) (project (k p.1) (L.adjoint 1)) p.2,
        Raw.integralSample_measurable W (a:=a) hV hf (e (L.adjoint 1)),
        fun t => Raw.integralSample_ae W (a:=a) (X:=fun z => V (t,z)) (j:=k t) (he t)
          (hg t) (hs t) L⟩)
  exact ⟨Y,fun t z => U (t,z),hm,hU.stronglyMeasurable,fun t => ⟨hy t,hu t⟩⟩

def realize : Realization W v d := by
  choose Y U hY hU hv using fun i => realize_one W (d.moving i) (v.measured_F W d i)
    (fun t => (v.price W d i t).1)
  exact ⟨Y,U,hY,hU,fun i t => (hv i t).1,fun i t => (hv i t).2⟩

def motion : Motion (ℕ → Ω) Γ I (Directions n) where
  active _ := d.active
  weight _ := d.weight
  denom _ := d.denom
  h t i := d.h i t
  noise t i := scalarSample W (d.h i t)
  localY t i := (v.realize W d).Y i t
  primitive t i := (v.realize W d).U i t

end Readings
end Raw
end Critical.Tangent.Cylindrical

