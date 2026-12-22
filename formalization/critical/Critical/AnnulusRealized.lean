import Critical.AnnulusStencil

/-! From normalized local energies and disjoint stencil pairs to a real noise motion. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularRealizedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance AnnulusRealizedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance AnnulusRealizedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}
    {ρ : Measure Γ} [IsFiniteMeasure ρ]


variable {W} {d : Stencil Γ I n A} [StandardBorelSpace Ω] [Nonempty Ω]
namespace Stencil.Energies

variable (e : Energies W a d)

def offsets (ha : 1 ≤ A) (hr : ρ.real univ ≤ Real.exp (2*A)) :
    Offsets W a e.motion ρ A where
  region t i := d.region i t
  cells t p _ := e.realize.packet p.1 t
  unit := d.unit
  perpendicular := d.perpendicular
  scalar t p _ := ⟨(scalarSample_measurable W (d.measured p.2)).comp
    (measurable_const.prodMk measurable_id),scalarSample_ae W (d.h p.2 t)⟩
  measured := e.motion_measured.aestronglyMeasurable
  M := Real.exp (48*A)
  squares := by
    refine .of_forall fun t => e.motion.expense_bound ha t d.count d.coeff ?_
    intro p _
    refine Eq.trans_le ?_ (e.cost p.1 t)
    exact integral_congr_ae ((e.realize.agrees p.1 t).mono fun _ hz => congrArg (· ^2) hz)
  price := Motion.price_bound hr

omit [IsFiniteMeasure ρ] in
theorem inactive (ha : 1 ≤ A) (hr : ρ.real univ ≤ Real.exp (2*A)) (l : ℕ)
    (hs : ∀ t, ∀ p ∈ d.active, coord n l (d.h p.2 t) = 0 ∧
      ∀ u, coord n l (d.region p.1 t u) = 0) : (e.offsets ha hr).Inactive l := .of_forall hs

end Stencil.Energies
end Channel
end Critical.Tangent.Cylindrical

