import Critical.AnnulusTests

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

abbrev chart (b : Motion Ω Γ I H) (μ : Measure Ω) (t : Γ) (p : I × I) :=
  Region μ (b.localY t p.1) (b.noise t p.2) (b.primitive t p.1)

structure Charts (b : Motion Ω Γ I H) (μ : Measure Ω) (ρ : Measure Γ) where
  cell : ∀ t, ∀ p ∈ b.active t, b.chart μ t p
  regular : ∀ᵐ t ∂ρ, ∀ p, ∀ hp : p ∈ b.active t, (cell t p hp).Regular
  measured : AEStronglyMeasurable (fun q : Ω × Γ => b.raw q.2 q.1) (μ.prod ρ)
  square : Integrable (fun q : Ω × Γ => ‖b.raw q.2 q.1‖^2) (μ.prod ρ)

namespace Charts

variable (d : b.Charts μ ρ)

def Differentiates (B : Ω → ℝ) (D : Ω → H →L[ℝ] ℝ) : Prop :=
  ∀ᵐ t ∂ρ, ∀ p, ∀ hp : p ∈ b.active t, Nonempty ((d.cell t p hp).Shift B D (b.h t p.2)) ∧
    (d.cell t p hp).rotate B D

include d in
omit [IsFiniteMeasure ρ] [IsFiniteMeasure μ] in
theorem aggregate : MemLp (fun q : Ω × Γ => b.raw q.2 q.1) 2 (μ.prod ρ) :=
  (memLp_two_iff_integrable_sq_norm d.measured).mpr d.square

theorem usable (hf : Functional μ B D K) (h : d.Differentiates B D) :
    b.Usable μ ρ B D := by
  have hi := d.aggregate.integrable (by norm_num)
  refine ⟨?_,hi.prod_right_ae,?_⟩
  · filter_upwards [d.regular,h] with t ht he
    intro p hp
    obtain ⟨⟨hl⟩,ho⟩ := he p hp
    exact ⟨(d.cell t p hp).slot (ht p hp) hf hl ho⟩
  · have hm : AEStronglyMeasurable (fun p : Ω × Γ => D p.1) (μ.prod ρ) :=
      hf.derivative.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hc : Continuous (fun p : (H →L[ℝ] ℝ) × H => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hi.norm.const_mul K).mono'
      (hc.comp_aestronglyMeasurable (hm.prodMk d.measured))
      ((Measure.quasiMeasurePreserving_fst.ae hf.point).mono fun _ hz => hz _)

omit [IsFiniteMeasure μ] in
private theorem average_bound {f : Γ → H} (hi : Integrable f ρ)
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
theorem cost (hf : Functional μ B D K) :
    Integrable (fun z => (D z (b.average ρ z))^2) μ ∧
    (∫ z, (D z (b.average ρ z))^2 ∂μ) ≤ K^2 * ρ.real univ *
      ∫ q, ‖b.raw q.2 q.1‖^2 ∂μ.prod ρ := by
  have hi := d.aggregate.integrable (by norm_num)
  have he : ∀ᵐ z ∂μ, (D z (b.average ρ z))^2 ≤
      K^2 * ρ.real univ * ∫ t, ‖b.raw t z‖^2 ∂ρ := by
    filter_upwards [hi.prod_right_ae,d.square.prod_right_ae,hf.point] with z hz ht hd
    rw [← sq_abs,← Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hd _) 2).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (average_bound hz ht) (sq_nonneg _)
  have hm : AEStronglyMeasurable (b.average ρ) μ := d.measured.integral_prod_right'
  have hu := d.square.integral_prod_left.const_mul (K^2 * ρ.real univ)
  have hc : Integrable (fun z => (D z (b.average ρ z))^2) μ :=
    hu.mono' ((hf.apply hm).pow 2) (he.mono fun _ hz => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)
  refine ⟨hc,(integral_mono_ae hc hu he).trans_eq ?_⟩
  rw [integral_const_mul,integral_prod _ d.square]

end Charts
end Motion
end Critical.Tangent
