import Critical.AnnulusWiener
import FixedMass.PhysicalContourGaussianTail

/-! Every normalized Gaussian channel has all moments jointly with the grid offset. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularScalarLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance AnnulusScalarLawSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance AnnulusScalarLawBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


variable {Γ : Type} [MeasurableSpace Γ]


local notation "γ" => gaussianReal 0 1

theorem standard_moments (p : ℕ) : MemLp (fun x : ℝ => x) p γ := by
  have hg := centeredGaussian_hasSubgaussianMGF 1
  have ht : MemLp (fun x : ℝ => Real.exp x + Real.exp (-x)) p γ := by
    simpa only [one_mul,neg_mul,Pi.add_apply,ENNReal.coe_natCast] using
      (hg.memLp_exp_mul 1 p).add (hg.memLp_exp_mul (-1) p)
  apply ht.mono' measurable_id.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,id_eq]
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-x),Real.exp_pos x],
    by linarith [Real.add_one_le_exp x,Real.exp_pos (-x)]⟩

theorem scalarSample_law {ρ : Measure Γ} [IsProbabilityMeasure ρ]
    {F : Γ → Directions n} (hf : StronglyMeasurable F) (hu : ∀ t, ‖F t‖ = 1) :
    MeasurePreserving (fun p : (ℕ → Ω) × Γ => scalarSample W (F p.2) p.1) ((ν₀).prod ρ) γ := by
  have hm : Measurable (fun p : (ℕ → Ω) × Γ => scalarSample W (F p.2) p.1) := (scalarSample_measurable W hf).comp measurable_swap
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs)]
  have he (t : Γ) : (ν₀) (scalarSample W (F t) ⁻¹' s) = (γ) s := by
    have hh : Measurable (scalarSample W (F t)) :=
      (scalarSample_measurable W hf).comp (measurable_const.prodMk measurable_id)
    rw [← Measure.map_apply hh hs,Measure.map_congr (scalarSample_ae W _),(joint W n).law,hu]
    norm_num
  refine (lintegral_congr_ae (g:=fun _ => (γ) s) (.of_forall he)).trans ?_
  rw [lintegral_const,measure_univ,mul_one]

theorem scalarSample_moment {ρ : Measure Γ} [IsProbabilityMeasure ρ]
    {F : Γ → Directions n} (hf : StronglyMeasurable F) (hu : ∀ t, ‖F t‖ = 1) (p : ℕ) :
    MemLp (fun q : (ℕ → Ω) × Γ => scalarSample W (F q.2) q.1) p ((ν₀).prod ρ) :=
  (standard_moments p).comp_measurePreserving (scalarSample_law W hf hu)

end Channel
end Critical.Tangent.Cylindrical

