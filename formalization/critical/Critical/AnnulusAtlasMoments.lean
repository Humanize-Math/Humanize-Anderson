import Critical.AnnulusAtlasProjection
import Critical.AnnulusFourthCells

/-! Moments of the displacement formed with all unclipped noise coordinates. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annularAtlasMomentsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularAtlasMomentsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Readings

variable (v : Readings a Γ I A) (d : Stencil Γ I n A)



variable {ρ : Measure Γ} [IsProbabilityMeasure ρ]
local notation "γ" => gaussianReal 0 1
local notation "M" => (Real.exp (10*A) + Real.exp (10*A))

theorem pair_bound (p : I × I) (hp : p ∈ d.active) :
    ∀ᵐ q ∂(ν₀).prod ρ, |(v.motion W d).localY q.2 p.1 q.1| ≤ M ∧
        ‖(v.motion W d).primitive q.2 p.1 q.1‖ ≤ Turn.stop * M := by
  let c := v.realize W d
  refine Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (p := fun q : Γ × (ℕ → Ω) => |c.Y p.1 q.1 q.2| ≤ M ∧
      ‖c.U p.1 q.1 q.2‖ ≤ Turn.stop * M) ?_
  have hh : MeasurableSet {q : Γ × (ℕ → Ω) | |c.Y p.1 q.1 q.2| ≤ M ∧
      ‖c.U p.1 q.1 q.2‖ ≤ Turn.stop * M} :=
    (measurableSet_le (c.tested p.1).abs measurable_const).inter
      (measurableSet_le (c.moved p.1).norm.measurable measurable_const)
  apply (Measure.ae_prod_iff_ae_ae hh).mpr
  filter_upwards with t
  have ht : ∀ᵐ z ∂ν₀, |c.Y p.1 t z| ≤ M := by
    filter_upwards [c.local_test p.1 t] with z hz
    rw [hz]
    exact v.bound_F W d _ _ _
  obtain ⟨b,hr,hi,_⟩ := v.single W d t p hp
  exact ht.and (b.primitive_essential hr hi (by positivity) ht)

theorem fourth (ha : 2 ≤ A) (hA : (∫ x, Motion.unitCost x ∂γ) ≤ Real.exp A) :
    let b := v.motion W d
    Integrable (fun z => ‖b.average ρ z‖^4) ν₀ ∧
      (∫ z, ‖b.average ρ z‖^4 ∂ν₀) ≤ Real.exp (97*A) := by
  obtain ⟨c,_⟩ := v.pack W d (ρ:=ρ) (by linarith only [ha])
  have hi := c.aggregate.integrable (by norm_num)
  exact Stencil.fourth_core W d ha hA _ hi (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (v.pair_bound W d)

theorem moment {k : ℕ} (hk : k ≠ 0) : MemLp ((v.motion W d).average ρ) k ν₀ := by
  apply Motion.average_moment hk
  let b := v.motion W d
  let G (p : I × I) (q : (ℕ → Ω) × Γ) :=
    ‖-d.weight p.1 p.2/d.denom p.1‖ * (M + Turn.stop * M * ‖b.noise q.2 p.2 q.1‖)
  have he (p) (hp : p ∈ d.active) : MemLp (G p) k ((ν₀).prod ρ) := by
    have hg := scalarSample_moment W (ρ:=ρ) (d.measured p.2) (fun t => d.unit t _ hp) k
    exact ((memLp_const M).add (hg.norm.const_mul (Turn.stop*M))).const_mul _
  refine (memLp_finset_sum d.active (f:=G) he).mono'
    (v.measured_raw W d).aestronglyMeasurable ?_
  filter_upwards [(ae_ball_iff d.active.countable_toSet).mpr (v.pair_bound W d)] with q hq
  refine (norm_sum_le d.active (fun p => b.term q.2 p q.1)).trans ?_
  refine Finset.sum_le_sum fun p hp => ?_
  change ‖(-d.weight p.1 p.2/d.denom p.1) • (b.localY q.2 p.1 q.1 • d.h p.2 q.2 -
    b.noise q.2 p.2 q.1 • b.primitive q.2 p.1 q.1)‖ ≤
      ‖-d.weight p.1 p.2/d.denom p.1‖ * (M + Turn.stop * M * ‖b.noise q.2 p.2 q.1‖)
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,d.unit q.2 p hp,mul_one,Real.norm_eq_abs,mul_comm (Turn.stop*M)]
  exact add_le_add (hq p hp).1 (mul_le_mul_of_nonneg_left (hq p hp).2 (norm_nonneg _))

end Readings
end Raw
end Critical.Tangent.Cylindrical

