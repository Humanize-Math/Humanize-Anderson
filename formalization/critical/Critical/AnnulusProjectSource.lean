import Critical.AnnulusAtlasRead

/-! Conditioning the measured tangent, including the indicator testing future radii. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularProjectSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000


open Critical.Sampling
variable {Ω E Γ : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → E} {F : Ω → ℝ} {M : ℝ}

structure Rebuild (μ : Measure Ω) (T : Ω → E) where
  measured : Measurable T
  restore : E × ℝ → Ω
  law : MeasurePreserving restore ((μ.map T).prod coin) μ
  value : ∀ᵐ p ∂(μ.map T).prod coin, T (restore p) = p.1

namespace Rebuild

def create [StandardBorelSpace Ω] [Nonempty Ω] [AddGroup E] [MeasurableSingletonClass E]
    [MeasurableSub₂ E] (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Measurable T) :
    Rebuild μ T := by
  let hs := reconstruct (show MeasurePreserving T μ (μ.map T) from ⟨h,rfl⟩)
  exact ⟨h,hs.choose,hs.choose_spec.1,hs.choose_spec.2⟩

variable (b : Rebuild μ T)

def average (F : Ω → ℝ) (x : E) := ∫ u, F (b.restore (x,u)) ∂coin

omit [IsProbabilityMeasure μ] in
theorem bounded (hb : ∀ z, |F z| ≤ M) (x : E) : |b.average F x| ≤ M := by
  rw [← Real.norm_eq_abs,average]
  refine (norm_integral_le_of_norm_le_const (C:=M) (.of_forall fun u => ?_)).trans ?_
  · simpa only [Real.norm_eq_abs] using hb (b.restore (x,u))
  · simp [Measure.real]

omit [IsProbabilityMeasure μ] in
theorem averaged {G : Γ → Ω → ℝ} (hg : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (fun t => b.average (G t))) := by
  have he : Measurable (fun p : (Γ × E) × ℝ => G p.1.1 (b.restore (p.1.2,p.2))) :=
    hg.comp (measurable_fst.fst.prodMk
      (b.law.measurable.comp (measurable_fst.snd.prodMk measurable_snd)))
  exact (he.stronglyMeasurable.integral_prod_right' (ν:=coin)).measurable

theorem identity (hf : Measurable F) (hb : ∀ z, |F z| ≤ M) {g : E → ℝ}
    (hg : Measurable g) {K : ℝ} (hk : ∀ x, |g x| ≤ K) :
    (∫ z, g (T z) * b.average F (T z) ∂μ) = ∫ z, g (T z) * F z ∂μ := by
  letI : IsProbabilityMeasure (μ.map T) := isProbabilityMeasure_map b.measured.aemeasurable
  let V (p : E × ℝ) := g p.1 * F (b.restore p)
  have hv : Measurable V := (hg.comp measurable_fst).mul (hf.comp b.law.measurable)
  have hi : Integrable V ((μ.map T).prod coin) := by
    refine (integrable_const (K*M)).mono' hv.aestronglyMeasurable (.of_forall fun p => ?_)
    unfold V
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hk _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hk p.1))
  have hm : Measurable (b.average F) :=
    ((hf.comp b.law.measurable).stronglyMeasurable.integral_prod_right' (ν:=coin)).measurable
  rw [← integral_map b.measured.aemeasurable (hg.mul hm).aestronglyMeasurable]
  have he : (∫ x, g x * b.average F x ∂μ.map T) = ∫ p, V p ∂(μ.map T).prod coin := by
    rw [integral_prod _ hi]
    simp only [average,V,integral_const_mul]
  refine he.trans ?_
  have hl := integral_map b.law.measurable.aemeasurable
    (μ:=(μ.map T).prod coin) ((hg.comp b.measured).mul hf).aestronglyMeasurable
  rw [b.law.map_eq] at hl
  refine Eq.trans ?_ hl.symm
  apply integral_congr_ae
  filter_upwards [b.value] with p hp
  simp only [Function.comp_apply,hp,V]

end Rebuild
end Critical.Tangent.Cylindrical

