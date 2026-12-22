import Critical.AnnulusCharts
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1



variable {Γ I : Type} [MeasurableSpace Γ]
    {ρ : Measure Γ} [IsProbabilityMeasure ρ] [IsFiniteMeasure μ]
    {K : ℝ} {b : Motion Ω Γ I H}

namespace Motion



theorem average_moment {k : ℕ} (hk : k ≠ 0)
    (hu : MemLp (fun q : Ω × Γ => b.raw q.2 q.1) k (μ.prod ρ)) :
    MemLp (b.average ρ) k μ := by
  have hi := hu.integrable (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
  have he := hu.integrable_norm_pow hk
  have hm : AEStronglyMeasurable (b.average ρ) μ := hu.aestronglyMeasurable.integral_prod_right'
  have hf : Integrable (fun z => ‖b.average ρ z‖ ^ k) μ := by
    refine he.integral_prod_left.mono' (hm.norm.pow k) ?_
    filter_upwards [hi.prod_right_ae,he.prod_right_ae] with z hz ht
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm
      (μ:=ρ) (fun t => b.raw t z)) k).trans ?_
    exact (convexOn_pow k).map_integral_le (continuous_id.pow k).continuousOn
      isClosed_Ici (.of_forall fun _ => norm_nonneg _) hz.norm ht
  apply (integrable_norm_rpow_iff hm (by exact_mod_cast hk) (by simp)).mp
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hf

end Motion
end Critical.Tangent

