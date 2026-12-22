import Critical.AnnulusCharts

noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1



variable {Γ I : Type} [MeasurableSpace Γ]
    {ρ : Measure Γ} [IsFiniteMeasure ρ] [IsFiniteMeasure μ]
    {K : ℝ} {b : Motion Ω Γ I H}

namespace Motion


namespace Charts
variable (d : b.Charts μ ρ)

omit [IsFiniteMeasure μ] in
private theorem average_norm {f : Γ → H} (hi : Integrable f ρ)
    (hs : Integrable (fun t => ‖f t‖^2) ρ) :
    ‖∫ t, f t ∂ρ‖^2 ≤ ρ.real univ * ∫ t, ‖f t‖^2 ∂ρ := by
  have ha := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable.norm).mpr hs
  have hb : MemLp (fun _ => (1:ℝ)) 2 ρ := memLp_const _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun _ => (1:ℝ)) (g:=fun t => ‖f t‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
      (by simpa using hb) (by simpa using ha)
  simp only [one_mul,Real.rpow_two,one_pow,integral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow] at hh
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm f).trans hh) 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt measureReal_nonneg,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]


include d in
theorem norm_average :
    Integrable (fun z => ‖b.average ρ z‖^2) μ ∧
    (∫ z, ‖b.average ρ z‖^2 ∂μ) ≤ ρ.real univ *
      ∫ q, ‖b.raw q.2 q.1‖^2 ∂μ.prod ρ := by
  have hi := d.aggregate.integrable (by norm_num)
  have he : ∀ᵐ z ∂μ, ‖b.average ρ z‖^2 ≤
      ρ.real univ * ∫ t, ‖b.raw t z‖^2 ∂ρ := by
    filter_upwards [hi.prod_right_ae,d.square.prod_right_ae] with z hz ht
    exact average_norm hz ht
  have hm : AEStronglyMeasurable (b.average ρ) μ := d.measured.integral_prod_right'
  have hu := d.square.integral_prod_left.const_mul (ρ.real univ)
  have hc : Integrable (fun z => ‖b.average ρ z‖^2) μ :=
    hu.mono' (hm.norm.pow 2) (he.mono fun _ hz => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)
  refine ⟨hc,(integral_mono_ae hc hu he).trans_eq ?_⟩
  rw [integral_const_mul,integral_prod _ d.square]

end Charts
end Motion
end Critical.Tangent

