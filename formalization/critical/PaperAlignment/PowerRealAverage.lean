import PaperAlignment.PowerRealBound
noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory ProbabilityTheory Filter Set FreeSum.RealOrder
open scoped ENNReal
set_option maxHeartbeats 550000
variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℝ} {f : α → H} {g : α → G} {B C : ℝ}

namespace MomentBound

theorem avg [IsFiniteMeasure μ] [NormedSpace ℝ H] {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {F : α × X → H}
    (h : MomentBound (μ.prod ρ) p F B) :
    MomentBound μ p (fun z => ∫ t, F (z,t) ∂ρ) B := by
  have hi := h.mem.integrable (order_ge p)
  have he := h.moment_integrable
  have hm := h.measured.integral_prod_right'
  have hu : ∀ᵐ z ∂μ, ‖∫ t, F (z,t) ∂ρ‖^power p ≤ ∫ t, ‖F (z,t)‖^power p ∂ρ := by
    filter_upwards [hi.prod_right_ae,he.prod_right_ae] with z hz ht
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) (power_pos p).le).trans ?_
    have hp : 1 ≤ power p := by rw [order_eq];linarith only [abs_nonneg p]
    exact (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const (power_pos p).le).continuousOn
      isClosed_Ici (.of_forall fun _ => norm_nonneg _) hz.norm ht
  have hu' : Integrable (fun z => ‖∫ t, F (z,t) ∂ρ‖^power p) μ :=
    he.integral_prod_left.mono' (hm.norm.aemeasurable.pow_const (power p)).aestronglyMeasurable
      (hu.mono fun _ hz => by rw [Real.norm_of_nonneg (by positivity)]; exact hz)
  exact of_moment h.pos hm hu' ((integral_mono_ae hu' he.integral_prod_left hu).trans
    ((integral_prod _ he).symm.le.trans h.moment))

section
variable {Γ : Type*} [MeasurableSpace Γ] {ρ : Measure Γ} [IsProbabilityMeasure ρ]
    [IsFiniteMeasure μ]

theorem sections {F : α × Γ → H} (hb : 0 ≤ B)
    (hm : AEStronglyMeasurable F (μ.prod ρ))
    (hf : ∀ t, MomentBound μ p (fun z => F (z,t)) B) :
    MomentBound (μ.prod ρ) p F B := by
  let G (q : α × Γ) := ‖F q‖^power p
  have hg : AEStronglyMeasurable G (μ.prod ρ) := (hm.norm.aemeasurable.pow_const (power p)).aestronglyMeasurable
  have hG (t) : (∫ z, G (z,t) ∂μ) ≤ B^power p := (hf t).moment
  have hi : Integrable G (μ.prod ρ) := by
    refine (integrable_prod_iff' hg).mpr
      ⟨.of_forall fun t => (hf t).moment_integrable,?_⟩
    refine (integrable_const (B^power p)).mono' hg.norm.prod_swap.integral_prod_right' ?_
    filter_upwards with t
    have hu : ∀ z, ‖G (z,t)‖ = G (z,t) := fun z =>
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) (power p))
    simp only [hu]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) (power p)))]
    exact hG t
  refine of_moment hb hm hi ?_
  rw [integral_prod_symm G hi]
  refine (integral_mono hi.integral_prod_right (integrable_const _) hG).trans_eq ?_
  simp


end



variable {Γ : Type*} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
    [IsFiniteMeasure μ]


/-- Local averages pay exactly the volume of the averaging region. -/
theorem set_average {F : α × Γ → ℝ} (hb : 0 ≤ B)
    (hm : ∀ ν : Measure Γ, IsProbabilityMeasure ν →
      AEStronglyMeasurable F (μ.prod ν))
    (hf : ∀ t, MomentBound μ p (fun z => F (z,t)) B) (S : Set Γ) :
    MomentBound μ p (fun z => ∫ t in S, F (z,t) ∂ρ) (ρ.real S * B) := by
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
  have h := ((sections hb (hm ν he) hf).avg).scale (ρ.real S)
  have hf' (z : α) : ρ.real S • (∫ t, F (z,t) ∂ν) = ∫ t in S, F (z,t) ∂ρ := by
    unfold ν
    rw [integral_smul_measure,ENNReal.toReal_inv,←Measure.real,smul_smul,
      mul_inv_cancel₀ hc.ne',one_smul]
  simpa only [hf',Real.norm_of_nonneg hc.le] using h

end MomentBound
end Critical.Tangent.Even



end
