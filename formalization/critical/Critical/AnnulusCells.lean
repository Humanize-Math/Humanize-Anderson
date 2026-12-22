import Critical.AnnulusConditional

/-! T:Z, centering the cell tests by conditioning on the spatial and level restrictions. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularCellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance AnnulusCellsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance AnnulusCellsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}
    {ρ : Measure Γ} [IsFiniteMeasure ρ]


namespace Stencil

structure Observations (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Fin n → Channel) (Γ I : Type) [MeasurableSpace Γ] (A : ℝ) where
  G : I → Γ → Bundle a → ℝ
  measured : ∀ i, Measurable (Function.uncurry (G i))
  second : ∀ i t, Integrable (fun z => G i t (record W a z)^2)
    (Seed.product P : Measure (ℕ → Ω))
  cost : ∀ i t, (∫ z, G i t (record W a z)^2
    ∂(Seed.product P : Measure (ℕ → Ω))) ≤ Real.exp (20*A)

variable {W} (d : Stencil Γ I n A) (v : Observations W a Γ I A)

def condition : Energies W a d where
  F i t := Conditional.center ν₀ (record W a) (localField W a (d.region i t)) (v.G i t)
  measured i := Conditional.moving (V:=fun t => localField W a (d.region i t))
    (P:=ν₀) (F:=v.G i) ((d.moving i).field W a) (record_measurable W a) (v.measured i)
  second i t := (Conditional.estimate (test W a) (local_test W a (d.region i t))
    (F:=v.G i t) ((v.measured i).comp (measurable_const.prodMk measurable_id)) (v.second i t)).1
  centered i t := (Conditional.estimate (test W a) (local_test W a (d.region i t))
    (F:=v.G i t) ((v.measured i).comp (measurable_const.prodMk measurable_id)) (v.second i t)).2.1
  cost i t := ((Conditional.estimate (test W a) (local_test W a (d.region i t))
    (F:=v.G i t) ((v.measured i).comp (measurable_const.prodMk measurable_id))
      (v.second i t)).2.2).trans (v.cost i t)

variable [StandardBorelSpace Ω] [Nonempty Ω]

def hasOffsets (ha : 1 ≤ A) (hr : ρ.real univ ≤ Real.exp (2*A)) :
    Offsets W a (d.condition v).motion ρ A := (d.condition v).offsets ha hr

theorem motion_read (i : I) (t : Γ) :
    (d.condition v).motion.localY t i =ᵐ[ν₀] fun z =>
      (∫ y, v.G i t (localField W a (d.region i t) z +
        (record W a y-localField W a (d.region i t) y)) ∂(Seed.product P : Measure (ℕ → Ω))) -
      ∫ y, v.G i t (record W a y) ∂(Seed.product P : Measure (ℕ → Ω)) :=
  (d.condition v).realize.agrees i t

end Stencil
end Channel
end Critical.Tangent.Cylindrical

