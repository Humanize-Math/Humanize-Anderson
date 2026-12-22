import Critical.AnnulusEvenSections


noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

namespace Bound

variable {Γ : Type*} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
    [IsFiniteMeasure μ]


/-- Local averages pay exactly the volume of the averaging region. -/
theorem set_average {F : α × Γ → ℝ} (hp : p ≠ 0) (hb : 0 ≤ B)
    (hm : ∀ ν : Measure Γ, IsProbabilityMeasure ν →
      AEStronglyMeasurable F (μ.prod ν))
    (hf : ∀ t, Bound μ p (fun z => F (z,t)) B) (S : Set Γ) :
    Bound μ p (fun z => ∫ t in S, F (z,t) ∂ρ) (ρ.real S * B) := by
  by_cases hs : ρ S = 0
  · have hh : ρ.restrict S = 0 := Measure.restrict_eq_zero.mpr hs
    simpa only [hh,integral_zero_measure,Measure.real,hs,ENNReal.toReal_zero,zero_mul]
      using (zero (H:=ℝ) (μ:=μ) (p:=p))
  let ν := (ρ S)⁻¹ • ρ.restrict S
  haveI he : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    unfold ν
    rw [ Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hs (measure_ne_top ρ S)
  have hc : 0 < ρ.real S := ENNReal.toReal_pos hs (measure_ne_top ρ S)
  have h := ((sections hp hb (hm ν he) hf).avg hp).scale (ρ.real S)
  have hf' (z : α) : ρ.real S • (∫ t, F (z,t) ∂ν) = ∫ t in S, F (z,t) ∂ρ := by
    unfold ν
    rw [integral_smul_measure,ENNReal.toReal_inv,←Measure.real,smul_smul,
      mul_inv_cancel₀ hc.ne',one_smul]
  simpa only [hf',Real.norm_of_nonneg hc.le] using h

end Bound
end Critical.Tangent.Even

