import Critical.TransitArcWeightedNorm

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcWeightedMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcWeightedMeanTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}


variable {W : Fin b.n → ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Fin b.n → Ω → ℝ}

def weightAt (b : Seed.Cover w) (Z : Fin b.n → Ω → ℝ) (u : H) (z : Ω) :=
  weightedNorm b (fun i => Z i z) u

omit [IsProbabilityMeasure μ] in
theorem weight_moment (h : ∀ i, MemLp (Z i) 2 μ)
    (hh : ∀ i, (∫ z, (Z i z)^2 ∂μ) ≤ A^2) (u : H) :
    MemLp (weightAt b Z u) 2 μ ∧ (∫ z, (weightAt b Z u z)^2 ∂μ) ≤ A^2*‖u‖^2 := by
  let F (i : Fin b.n) (z : Ω) := (Z i z * ‖slice b i u‖)^2
  have hf (i) : Integrable (F i) μ := by
    simp only [F,mul_pow]
    exact (h i).integrable_sq.mul_const _
  have hg (z) : (weightAt b Z u z)^2 = ∑ i, F i z := weighted_sq _ _ _
  constructor
  · have hm : AEStronglyMeasurable (weightAt b Z u) μ := by
      exact Real.continuous_sqrt.comp_aestronglyMeasurable
        (integrable_finset_sum _ (fun i _ => hf i)).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    simp only [Real.norm_eq_abs,sq_abs,hg]
    exact integrable_finset_sum _ (fun i _ => hf i)
  simp_rw [hg]
  rw [integral_finset_sum _ (fun i _ => hf i),← slice_squares b u,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [F,mul_pow,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hh i) (sq_nonneg _)

theorem weight_mean (h : ∀ i, MemLp (Z i) 2 μ) (ha : 0 < A)
    (hh : ∀ i, (∫ z, (Z i z)^2 ∂μ) ≤ A^2) (u : H) (hu : ‖u‖ = 1) :
    Integrable (weightAt b Z u) μ ∧ (∫ z, weightAt b Z u z ∂μ) ≤ A := by
  obtain ⟨hl,he⟩ := weight_moment h hh u
  rw [hu,one_pow,mul_one] at he
  have hv := ProbabilityTheory.variance_nonneg (weightAt b Z u) μ
  rw [ProbabilityTheory.variance_def' hl] at hv
  simp only [Pi.pow_apply] at hv
  refine ⟨hl.integrable (by norm_num),?_⟩
  nlinarith only [ha,hv,he]

end Critical.Trajectory.FirstContact.Outer.Modulation
