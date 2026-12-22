import Critical.AnnulusOrbit

noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option maxHeartbeats 210000

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {Y B : α → ℝ} {G : α × X → ℝ}
local notation "γ" => μ.prod ρ

namespace Turn
variable (r : Turn μ ρ)

def inverse : Turn μ ρ where
  mix t := r.mix (-t)
  joint := r.joint.comp (measurable_fst.prodMk measurable_snd.neg)
  law t := r.law (-t)
  undo t := r.undo (-t)

def pull (Y : α → ℝ) (a : α) (p : X × ℝ) := Y (r.mix (-p.2) (a,p.1)).1

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem pull_meas (hY : Measurable Y) : Measurable (Function.uncurry (r.pull Y)) :=
  hY.comp ((r.inverse.joint.comp MeasurableEquiv.prodAssoc.symm.measurable).fst)

theorem pull_square (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ) :
    Integrable (fun x => r.pull Y x.1 x.2 ^ 2) (μ.prod (ρ.prod arc)) := by
  have hh : Integrable (fun p => Y p.1 ^ 2) γ := by
    simpa only [mul_one] using hy.mul_prod (integrable_const (μ:=ρ) (1:ℝ))
  have hi := r.inverse.square_mix (G:=fun p => Y p.1) (hY.comp measurable_fst) hh
  exact ((measurePreserving_prodAssoc μ ρ arc).integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hi

theorem pull_pair (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ)
    (hG : Measurable G) (hg : Integrable (fun p => G p ^ 2) γ) :
    Integrable (fun p => r.pull Y p.1 p.2 * G (p.1,p.2.1)) (μ.prod (ρ.prod arc)) := by
  have hh : Integrable (fun p => G (p.1,p.2.1) ^ 2) (μ.prod (ρ.prod arc)) := by
    apply ((measurePreserving_prodAssoc μ ρ arc).integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp
    simpa only [mul_one] using hg.mul_prod (integrable_const (μ:=arc) (1:ℝ))
  exact ((memLp_two_iff_integrable_sq (r.pull_meas hY).aestronglyMeasurable).mpr
    (r.pull_square hY hy)).integrable_mul
      ((memLp_two_iff_integrable_sq (hG.comp (measurable_fst.prodMk measurable_snd.fst)).aestronglyMeasurable).mpr hh)

theorem pull_mehler (h : r.Orbit B G) (hf : r.Fresh Y)
    (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ)
    (hc : (∫ a, Y a ∂μ) = 0) (hB : Measurable B) (hb : Integrable (fun p => B p ^ 2) μ)
    (hG : Measurable G) (hg : Integrable (fun p => G p ^ 2) γ) :
    (∫ a, ∫ p, r.pull Y a p * G (a,p.1) ∂ρ.prod arc ∂μ) = ∫ a, Y a * B a ∂μ := by
  let f (p : α × X × ℝ) := r.pull Y p.1 p.2 * G (p.1,p.2.1)
  have hi : Integrable f (μ.prod (ρ.prod arc)) := r.pull_pair hY hy hG hg
  rw [← integral_prod _ hi,← (measurePreserving_prodAssoc μ ρ arc).integral_comp' f]
  have hi' := (measurePreserving_prodAssoc μ ρ arc).integrable_comp hi.aestronglyMeasurable |>.mpr hi
  exact (integral_prod_symm _ hi').trans (r.mehler h hf hY hy hc hB hb hG hg)

end Turn
end Critical.Tangent
