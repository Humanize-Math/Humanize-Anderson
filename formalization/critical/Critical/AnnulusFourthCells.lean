import Critical.AnnulusFourthCost
import Critical.AnnulusCellMoments

/-! Averaged fourth moment for the finite Gaussian stencil. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularFourthCellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance AnnulusFourthCellsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance AnnulusFourthCellsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}
    {ρ : Measure Γ} [IsProbabilityMeasure ρ] {M : ℝ}


namespace Stencil

variable {W} {d : Stencil Γ I n A} [StandardBorelSpace Ω] [Nonempty Ω]



local notation "γ" => gaussianReal 0 1

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem fourth_core (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : Stencil Γ I n A) (ha : 2 ≤ A) (hA : (∫ x, Motion.unitCost x ∂γ) ≤ Real.exp A)
    (b : Motion (ℕ → Ω) Γ I (Directions n))
    (hi : Integrable (fun q : (ℕ → Ω) × Γ => b.raw q.2 q.1) ((ν₀).prod ρ))
    (h₁ : ∀ t, b.active t = d.active)
    (h₂ : ∀ t i, b.h t i = d.h i t)
    (h₃ : ∀ t i, b.noise t i = scalarSample W (d.h i t))
    (h₄ : ∀ t, b.weight t = d.weight)
    (h₅ : ∀ t, b.denom t = d.denom)
    (hb : ∀ p ∈ d.active, ∀ᵐ q ∂(ν₀).prod ρ,
      |b.localY q.2 p.1 q.1| ≤ Real.exp (10*A) + Real.exp (10*A) ∧
        ‖b.primitive q.2 p.1 q.1‖ ≤ Turn.stop * (Real.exp (10*A) + Real.exp (10*A))) :
    Integrable (fun z => ‖b.average ρ z‖^4) ν₀ ∧
      (∫ z, ‖b.average ρ z‖^4 ∂ν₀) ≤ Real.exp (97*A) := by
  have hg (p) (hp : p ∈ d.active) :
      MeasurePreserving (fun q : (ℕ → Ω) × Γ => b.noise q.2 p.2 q.1) ((ν₀).prod ρ) γ := by
    simp only [h₃]
    exact scalarSample_law W (d.measured p.2) (fun t => d.unit t p hp)
  have he := b.raw_fourth hA h₁ d.count hi.aestronglyMeasurable hg (by
    intro p hp
    filter_upwards [hb p hp] with q hq
    exact b.term_fourth ha p q.2 q.1 (by rw [h₂];exact d.unit _ p hp)
      (by rw [h₄,h₅];exact d.coeff p hp) hq.1 hq.2)
  exact b.aggregate_fourth hi he.1 he.2

theorem fourth (d : Stencil Γ I n A) (v : Observations W a Γ I A)
    (ha : 2 ≤ A) (hA : (∫ x, Motion.unitCost x ∂γ) ≤ Real.exp A)
    (hb : ∀ i t x, |v.G i t x| ≤ Real.exp (10*A)) :
    let b := (d.condition v).motion
    Integrable (fun z => ‖b.average ρ z‖^4) ν₀ ∧
      (∫ z, ‖b.average ρ z‖^4 ∂ν₀) ≤ Real.exp (97*A) := by
  have he (i : I) (t : Γ) (f : (ℕ → Ω) → Bundle a) :
      ‖∫ z, v.G i t (f z) ∂ν₀‖ ≤ Real.exp (10*A) := by
    refine (norm_integral_le_of_norm_le_const (C:=Real.exp (10*A))
      (.of_forall fun z => ?_)).trans ?_
    · simpa only [Real.norm_eq_abs] using hb i t (f z)
    · simp [Measure.real]
  have hu (i : I) (t : Γ) (x : Bundle a) :
      |(d.condition v).F i t x| ≤ Real.exp (10*A) + Real.exp (10*A) := by
    change |(∫ z, v.G i t (x + (record W a z - localField W a (d.region i t) z)) ∂ν₀)
      - ∫ z, v.G i t (record W a z) ∂ν₀| ≤ _
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (he i t _) (he i t _))
  have hi := ((d.condition v).raw_moment (ρ:=ρ) hu (by positivity) 2).integrable (by norm_num)
  exact fourth_core W d ha hA _ hi (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun p hp => (d.condition v).term_bounded hu (by positivity) p hp)

end Stencil
end Channel
end Critical.Tangent.Cylindrical

