import Critical.TangentSlotTwin
import Critical.TransitArcLegChecks

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀}
    {X : α → ℂ} {Y : α × α → ℂ} {p : ℕ} {a r : ℝ}

/-- Fourth moments of heat kernel entries use the complex norm. -/
theorem complex_avg (h : Bound (law μ hm) p Y a) (hp : p ≠ 0)
    (hx : AEStronglyMeasurable X μ) (heq : X =ᵐ[μ] fun x => ∫ y, Y (x,y) ∂kernel μ hm x) :
    Bound μ p X a := by
  have hi : Integrable Y (μ ⊗ₘ kernel μ hm) := h.integral hp
  have he : Integrable (fun z => ‖Y z‖ ^ p) (μ ⊗ₘ kernel μ hm) := h.mem.integrable_norm_pow hp
  obtain ⟨hl,hr⟩ := (Measure.integrable_compProd_iff he.1).mp he
  simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hr
  have hu : ∀ᵐ z ∂μ, ‖X z‖^p ≤ ∫ t, ‖Y (z,t)‖^p ∂kernel μ hm z := by
    filter_upwards [((Measure.integrable_compProd_iff hi.1).mp hi).1,hl,heq] with z hz ht hz'
    rw [hz']
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) p).trans ?_
    exact (convexOn_pow p).map_integral_le (continuous_id.pow p).continuousOn
      isClosed_Ici (.of_forall fun _ => norm_nonneg _) hz.norm ht
  have hu' := hr.mono' (hx.norm.pow p)
    (hu.mono fun _ hz => by rw [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]; exact hz)
  exact Bound.of_moment hp h.pos hx hu' ((integral_mono_ae hu' hr hu).trans
    ((Measure.integral_compProd he).symm.le.trans (h.moment hp)))


theorem saved_complex (h : Bound μ p X a) (hp : p ≠ 0) (hm : m ≤ m₀) :
    Bound μ p (μ[X | m]) a := by
  refine complex_avg (h.lift _ (second μ hm)) hp ?_ (condExp_ae_eq_integral_condExpKernel hm (h.integral hp))
  exact (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable

theorem residual_complex (h : Bound (law μ hm) p (fun z => X z.1 - X z.2) r)
    (hp : p ≠ 0) (hi : Integrable X μ) :
    Bound μ p (fun z => X z - (μ[X | m]) z) r := by
  have hy : Integrable (fun z : α × α => X z.2) (μ ⊗ₘ kernel μ hm) :=
    ((second μ hm).integrable_comp hi.1).mpr hi
  refine complex_avg h hp (hi.1.sub (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable) ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hi,
    ((Measure.integrable_compProd_iff hy.1).mp hy).1] with x hx hx'
  change Integrable X (kernel μ hm x) at hx'
  rw [hx,integral_sub (integrable_const _) hx', integral_const,Measure.real,measure_univ,
    ENNReal.toReal_one,one_smul]
  rfl

end Critical.Tangent.Even.Pieces.Twin
