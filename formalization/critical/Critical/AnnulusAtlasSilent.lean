import Critical.AnnulusAtlasMoments

/-! The complete conditional row uses no fresh component after the last chosen cell level. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasSilentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annularAtlasSilentSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularAtlasSilentBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Readings

variable (v : Readings a Γ I A) (d : Stencil Γ I n A)



variable {ρ : Measure Γ} [IsProbabilityMeasure ρ]

theorem silent {l : ℕ} (ha : 1 ≤ A)
    (hs : ∀ t, ∀ p ∈ d.active, coord n l (d.h p.2 t) = 0 ∧
      ∀ u, coord n l (d.region p.1 t u) = 0) :
    ∀ᵐ z ∂ν₀, coord n l ((v.motion W d).average ρ z) = 0 := by
  let b := v.motion W d
  have ht (t) (p) (hp : p ∈ d.active) : ∀ᵐ z ∂ν₀, coord n l (b.term t p z) = 0 := by
    filter_upwards [(v.realize W d).identity p.1 t] with z hz
    have hh : coord n l (b.primitive t p.1 z) = 0 := by
      change coord n l ((v.realize W d).U p.1 t z) = 0
      rw [hz]
      exact (hs t p hp).2 _
    have hf : coord n l (b.h t p.2) = 0 := (hs t p hp).1
    simp only [Motion.term,map_smul,map_sub,hh,hf,smul_zero,sub_zero]
  let G (p : (ℕ → Ω) × Γ) := coord n l (b.raw p.2 p.1)
  have hg : Measurable G :=
    ((coord n l).continuous.comp_stronglyMeasurable (v.measured_raw W d)).measurable
  have hv : ∀ᵐ z ∂ν₀, ∀ᵐ t ∂ρ, G (z,t) = 0 := by
    refine (Measure.ae_ae_comm (p := fun z t => G (z,t) = 0)
      (measurableSet_eq_fun hg measurable_const)).mpr ?_
    filter_upwards with t
    filter_upwards [(ae_ball_iff d.active.countable_toSet).mpr (ht t)] with z hz
    change coord n l (∑ p ∈ d.active, b.term t p z) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero hz
  obtain ⟨c,_⟩ := v.pack W d (ρ:=ρ) ha
  filter_upwards [(c.aggregate.integrable (by norm_num)).prod_right_ae,hv] with z hz he
  rw [Motion.average,← (coord n l).integral_comp_comm hz]
  exact integral_eq_zero_of_ae he

end Readings
end Raw
end Critical.Tangent.Cylindrical

