import Critical.AnnulusMovingVersion
import Critical.AnnulusExpense
import Critical.AnnulusSupported

/-! Spatially disjoint annular pairs, a finite stencil and moving offsets. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularStencilFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance AnnulusStencilSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance AnnulusStencilBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}
    {ρ : Measure Γ} [IsFiniteMeasure ρ]

structure Stencil (Γ I : Type) [MeasurableSpace Γ] (n : ℕ) (A : ℝ) where
  active : Finset (I × I)
  weight : I → I → ℝ
  denom : I → ℝ
  region : I → Γ → RealTorusL2 →ₗᵢ[ℝ] Directions n
  moving : ∀ i, Moving (region i)
  h : I → Γ → Directions n
  measured : ∀ i, StronglyMeasurable (h i)
  unit : ∀ t, ∀ p ∈ active, ‖h p.2 t‖ = 1
  perpendicular : ∀ t, ∀ p ∈ active, ∀ u, ⟪region p.1 t u,h p.2 t⟫_ℝ = 0
  count : (active.card:ℝ) ≤ Real.exp (8*A)
  coeff : ∀ p ∈ active, |weight p.1 p.2/denom p.1| ≤ Real.exp (4*A)

namespace Stencil

structure Energies (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Fin n → Channel) (d : Stencil Γ I n A) where
  F : I → Γ → Bundle a → ℝ
  measured : ∀ i, Measurable (Function.uncurry (F i))
  second : ∀ i t, Integrable (fun z => F i t (localField W a (d.region i t) z)^2)
    (Seed.product P : Measure (ℕ → Ω))
  centered : ∀ i t, (∫ z, F i t (localField W a (d.region i t) z)
    ∂(Seed.product P : Measure (ℕ → Ω))) = 0
  cost : ∀ i t, (∫ z, F i t (localField W a (d.region i t) z)^2
    ∂(Seed.product P : Measure (ℕ → Ω))) ≤ Real.exp (20*A)

variable {W} {d : Stencil Γ I n A} [StandardBorelSpace Ω] [Nonempty Ω]

namespace Energies

structure Realization (e : Energies W a d) where
  Y : I → Γ → (ℕ → Ω) → ℝ
  U : I → Γ → (ℕ → Ω) → Directions n
  test : ∀ i, Measurable (Function.uncurry (Y i))
  vector : ∀ i, StronglyMeasurable (Function.uncurry (U i))
  packet : ∀ i t, Packet W a (d.region i t) (Y i t) (U i t)
  agrees : ∀ i t, Y i t =ᵐ[(Seed.product P : Measure (ℕ → Ω))]
    fun z => e.F i t (localField W a (d.region i t) z)

variable (e : Energies W a d)

def realize : Realization e := by
  choose Y U hY hU hv using fun i => (d.moving i).versions W (a:=a)
    (e.measured i) (e.second i) (e.centered i)
  exact ⟨Y,U,hY,hU,fun i t => Classical.choice (hv i t).1,fun i t => (hv i t).2⟩

def motion : Motion (ℕ → Ω) Γ I (Directions n) where
  active _ := d.active
  weight _ := d.weight
  denom _ := d.denom
  h t i := d.h i t
  noise t i := scalarSample W (d.h i t)
  localY t i := e.realize.Y i t
  primitive t i := e.realize.U i t

theorem motion_measured :
    StronglyMeasurable (fun z : (ℕ → Ω) × Γ => e.motion.raw z.2 z.1) := by
  refine Finset.stronglyMeasurable_sum (f:=fun p (z : (ℕ → Ω) × Γ) =>
    e.motion.term z.2 p z.1) d.active fun p _ => ?_
  have h₁ := ((e.realize.test p.1).comp measurable_swap).stronglyMeasurable
  have h₂ : StronglyMeasurable (fun z : (ℕ → Ω) × Γ => d.h p.2 z.2) :=
    (d.measured p.2).comp_measurable measurable_snd
  have h₃ := ((scalarSample_measurable W (d.measured p.2)).comp measurable_swap).stronglyMeasurable
  have h₄ := (e.realize.vector p.1).comp_measurable measurable_swap
  have hc : StronglyMeasurable (fun _ : (ℕ → Ω) × Γ => -d.weight p.1 p.2/d.denom p.1) :=
    stronglyMeasurable_const
  exact hc.smul ((h₁.smul h₂).sub (h₃.smul h₄))

end Energies
end Stencil
end Channel
end Critical.Tangent.Cylindrical

