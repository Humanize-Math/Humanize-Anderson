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

def centered (b : ℝ) :
    Sensor v (fun z => (B z - b)^2/2) (fun z => (B z - b) • d z) where
  read x := (c.read x - b)^2/2
  actual z := by rw [c.actual]
  smooth z := (((c.smooth z).sub contDiffAt_const).pow 2).div_const _
  derivative z := by
    have hh : HasDerivAt (fun x : ℝ => x^2/2) (c.read (v z)-b) (c.read (v z)-b) := by
      convert (((hasDerivAt_id' (c.read (v z)-b)).pow 2).div_const 2) using 1
      norm_num
    have he := hh.comp_hasFDerivAt (v z) ((c.derivative z).sub_const b)
    rw [c.actual] at he
    exact he
  bound := by
    obtain ⟨M,hM⟩ := c.bound
    refine ⟨(M+‖b‖)^2 / 2,fun z => ?_⟩
    rw [norm_div,norm_pow,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hM z) le_rfl)) 2) (by norm_num)
  lip := by
    obtain ⟨M,hM⟩ := c.bound
    obtain ⟨K,hK⟩ := c.lip
    refine ⟨⟨(|M|+‖b‖)*K,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    have hc (z) : ‖c.read (v z)-b‖ ≤ |M|+‖b‖ :=
      (norm_sub_le _ _).trans (add_le_add
        ((congrArg norm (c.actual z)).le.trans ((hM z).trans (le_abs_self _))) le_rfl)
    rw [dist_eq_norm,← sub_div,sq_sub_sq]
    have hi := hK.dist_le_mul (v z) (mem_range_self _) (v w) (mem_range_self _)
    rw [dist_eq_norm] at hi
    rw [norm_div,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      sub_sub_sub_cancel_right,NNReal.coe_mk]
    refine (div_le_div_of_nonneg_right (mul_le_mul
      ((norm_add_le _ _).trans (add_le_add (hc z) (hc w))) hi (norm_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring

end Sensor
end Critical.Tangent
