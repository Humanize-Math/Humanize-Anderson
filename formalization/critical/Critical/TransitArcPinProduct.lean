import Critical.AnnulusSensor

noncomputable section
namespace Critical.Tangent
open Topology Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Ω → E} {d : Ω → E →L[ℝ] ℝ}

namespace Sensor
variable (c : Sensor v B d)


variable {f : Ω → E →L[ℝ] ℝ}

def times (b : Sensor v Y f) :
    Sensor v (fun z => B z * Y z) (fun z => B z • f z + Y z • d z) where
  read x := c.read x * b.read x
  actual z := by rw [c.actual,b.actual]
  smooth z := (c.smooth z).mul (b.smooth z)
  derivative z := by
    simpa only [c.actual,b.actual] using (c.derivative z).mul (b.derivative z)
  bound := by
    obtain ⟨K,hK⟩ := c.bound
    obtain ⟨L,hL⟩ := b.bound
    refine ⟨|K| * L,fun z => ?_⟩
    rw [norm_mul]
    exact mul_le_mul ((hK z).trans (le_abs_self _)) (hL z) (norm_nonneg _) (abs_nonneg _)
  lip := by
    obtain ⟨K,hK⟩ := c.lip
    obtain ⟨L,hL⟩ := b.lip
    obtain ⟨R,hR⟩ := c.bound
    obtain ⟨S,hS⟩ := b.bound
    refine ⟨⟨|R| * L+K*|S|,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    have hc := hK.dist_le_mul (v z) (mem_range_self _) (v w) (mem_range_self _)
    have hb := hL.dist_le_mul (v z) (mem_range_self _) (v w) (mem_range_self _)
    rw [dist_eq_norm,c.actual,c.actual] at hc
    rw [dist_eq_norm,b.actual,b.actual] at hb
    rw [dist_eq_norm,c.actual,c.actual,b.actual,b.actual,NNReal.coe_mk,
      show B z * Y z - B w * Y w = B z * (Y z - Y w) + (B z - B w)*Y w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul ((hR z).trans (le_abs_self _)) hb (norm_nonneg _)
      (abs_nonneg _)) (mul_le_mul hc ((hS w).trans (le_abs_self _)) (norm_nonneg _)
      ((norm_nonneg _).trans hc))).trans_eq ?_
    ring

end Sensor
end Critical.Tangent
