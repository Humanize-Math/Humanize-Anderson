import Critical.AnnulusPacket
import Critical.AnnulusRawCost

/-! Local energy packets for motions of the full recorded noise. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularOffsetsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]

structure Offsets (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Fin n → Channel) (b : Motion (ℕ → Ω) Γ I (Directions n))
    (ρ : Measure Γ) (A : ℝ) where
  region : Γ → I → RealTorusL2 →ₗᵢ[ℝ] Directions n
  cells : ∀ t, ∀ p ∈ b.active t,
    Packet W a (region t p.1) (b.localY t p.1) (b.primitive t p.1)
  unit : ∀ t, ∀ p ∈ b.active t, ‖b.h t p.2‖ = 1
  perpendicular : ∀ t, ∀ p ∈ b.active t, ∀ u, ⟪region t p.1 u,b.h t p.2⟫_ℝ = 0
  scalar : ∀ t, ∀ p ∈ b.active t, Measurable (b.noise t p.2) ∧
    b.noise t p.2 =ᵐ[(Seed.product P : Measure (ℕ → Ω))] (joint W n).read (b.h t p.2)
  measured : AEStronglyMeasurable (fun z : (ℕ → Ω) × Γ => b.raw z.2 z.1)
    ((Seed.product P : Measure (ℕ → Ω)).prod ρ)
  M : ℝ
  squares : ∀ᵐ t ∂ρ, b.expense (Seed.product P : Measure (ℕ → Ω)) t ≤ M
  price : ρ.real univ * (ρ.real univ * M) ≤ Real.exp (52*A)

namespace Offsets
variable {W} {a : Fin n → Channel} {b : Motion (ℕ → Ω) Γ I (Directions n)}
    {A : ℝ} (h : Offsets W a b ρ A)

include h in
omit [IsFiniteMeasure ρ] in
theorem single (t : Γ) (p : I × I) (hp : p ∈ b.active t) :
    ∃ c : b.chart ν₀ t p, c.Regular ∧ (∀ w, ‖c.includeLocal w‖ = ‖w‖) ∧
      Nonempty (Spin c (record W a) (inject a) (b.h t p.2)) := by
  have he := h.scalar t p hp
  exact (h.cells t p hp).region (h.unit t p hp) (h.perpendicular t p hp)
    he.1 he.2

include h in
theorem pack :
    ∃ c : b.Charts ν₀ ρ,
      ρ.real univ * (∫ x, ‖b.raw x.2 x.1‖^2 ∂(ν₀).prod ρ) ≤ Real.exp (52*A) ∧
      ∀ᵐ t ∂ρ, ∀ p, ∀ hp : p ∈ b.active t,
        Nonempty (Spin (c.cell t p hp) (record W a) (inject a) (b.h t p.2)) := by
  choose c hc he hspin using h.single
  obtain ⟨hi,hb⟩ := b.average_cost (unit_second W) h.measured h.squares (.of_forall fun t p hp =>
    ⟨h.unit t p hp,c t p hp,hc t p hp,he t p hp⟩)
  exact ⟨⟨c,.of_forall hc,h.measured,hi⟩,(mul_le_mul_of_nonneg_left hb measureReal_nonneg).trans
    h.price,.of_forall hspin⟩

end Offsets
end Channel
end Critical.Tangent.Cylindrical

