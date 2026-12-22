import Critical.AnnulusTurn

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

/-- The angular derivative is minus the derivative in the innovation
direction. Identifying the two endpoints only needs almost sure equality. -/
def Orbit (B : α → ℝ) (G : α × X → ℝ) : Prop :=
  ∀ᵐ p ∂γ, ∃ f : ℝ → ℝ, f 0 = B p.1 ∧ f stop = B (r.mix stop p).1 ∧ Continuous f ∧
    (∃ K : ℝ≥0, LipschitzOnWith K f (Icc (0-1) (stop+1))) ∧
    ∀ᵐ t : ℝ, HasDerivAt f (-G (r.mix t p)) t

def Fresh (Y : α → ℝ) : Prop :=
  IndepFun (fun p => Y p.1) (fun p => (r.mix stop p).1) γ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem difference (h : r.Orbit B G) :
    ∀ᵐ p ∂γ, (∫ t, G (r.mix t p) ∂arc) = B p.1 - B (r.mix stop p).1 := by
  filter_upwards [h] with p hp
  obtain ⟨f,h₀,h₁,hf,⟨K,hK⟩,hd⟩ := hp
  have he := FixedMass.interval_integral_eq_sub_of_ae_deriv_lipschitz stop_nonneg hf hK hd
  rw [h₀,h₁,intervalIntegral.integral_of_le stop_nonneg,integral_neg] at he
  unfold arc
  linarith only [he]

theorem fresh_zero (h : r.Fresh Y) (hY : Measurable Y) (hB : Measurable B)
    (hc : (∫ a, Y a ∂μ) = 0) :
    (∫ p, Y p.1 * B (r.mix stop p).1 ∂γ) = 0 := by
  have h' : IndepFun (fun p => Y p.1) (fun p => B (r.mix stop p).1) γ :=
    h.comp measurable_id hB
  refine (h'.integral_mul (hY.comp measurable_fst).aestronglyMeasurable
    (hB.comp (r.law stop).measurable.fst).aestronglyMeasurable).trans ?_
  rw [integral_fun_fst,hc,smul_zero,zero_mul]

theorem mehler (h : r.Orbit B G) (hf : r.Fresh Y)
    (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ)
    (hc : (∫ a, Y a ∂μ) = 0) (hB : Measurable B) (hb : Integrable (fun p => B p ^ 2) μ)
    (hG : Measurable G) (hg : Integrable (fun p => G p ^ 2) γ) :
    (∫ t, ∫ p, Y (r.mix (-t) p).1 * G p ∂γ ∂arc) = ∫ a, Y a * B a ∂μ := by
  have hi := r.weighted hY hy hG hg
  calc
    _ = ∫ t, ∫ p, Y p.1 * G (r.mix t p) ∂γ ∂arc :=
      integral_congr_ae (.of_forall fun t => r.inverse_weight hY hG t)
    _ = ∫ p, ∫ t, Y p.1 * G (r.mix t p) ∂arc ∂γ :=
      (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
    _ = ∫ p, Y p.1 * B p.1 - Y p.1 * B (r.mix stop p).1 ∂γ := by
      apply integral_congr_ae
      filter_upwards [r.difference h] with p hp
      rw [integral_const_mul,hp,mul_sub]
    _ = _ := by
      have hl : Integrable (fun p => Y p.1 ^ 2) γ := by
        simpa only [mul_one] using hy.mul_prod (integrable_const (μ:=ρ) (1:ℝ))
      have hr : Integrable (fun p => B p.1 ^ 2) γ := by
        simpa only [mul_one] using hb.mul_prod (integrable_const (μ:=ρ) (1:ℝ))
      have hl' := (memLp_two_iff_integrable_sq
        (show Measurable (fun p : α × X => Y p.1) from hY.comp measurable_fst).aestronglyMeasurable).mpr hl
      have hr' := (memLp_two_iff_integrable_sq
        (show Measurable (fun p : α × X => B p.1) from hB.comp measurable_fst).aestronglyMeasurable).mpr hr
      have hr'' := (memLp_two_iff_integrable_sq
        (hB.comp (r.law stop).measurable.fst).aestronglyMeasurable).mpr
          (((r.law stop).integrable_comp hr.aestronglyMeasurable).mpr hr)
      rw [integral_sub (show Integrable (fun p => Y p.1 * B p.1) γ from hl'.integrable_mul hr')
        (show Integrable (fun p => Y p.1 * B (r.mix stop p).1) γ from hl'.integrable_mul hr''),
        r.fresh_zero hf hY hB hc,sub_zero]
      simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
        (integral_fun_fst (μ:=μ) (ν:=ρ) (fun a => Y a * B a))

end Turn
end Critical.Tangent
