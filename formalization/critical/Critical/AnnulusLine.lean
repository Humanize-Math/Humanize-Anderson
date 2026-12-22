import Critical.AnnulusRegion

noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1

namespace Region
variable (s : Region μ Y N V)

structure Shift (s : Region μ Y N V) (B : Ω → ℝ) (D : Ω → H →L[ℝ] ℝ) (h : H) where
  line : s.α → ℝ → ℝ
  version : ∀ᵐ a ∂s.ν, ∀ᵐ t ∂γ, B (s.sample (a,t)) = line a t
  bound : ∀ᵐ a ∂s.ν, ∃ M : ℝ, ∀ t, ‖line a t‖ ≤ M
  lip : ∀ᵐ a ∂s.ν, ∃ K : ℝ≥0, LipschitzWith K (line a)
  partialD : ∀ᵐ a ∂s.ν, ∀ᵐ t : ℝ, HasDerivAt (line a) (D (s.sample (a,t)) h) t

private theorem lip_product {f g : ℝ → ℝ} {K L : ℝ≥0} (hf : LipschitzWith K f)
    (hg : LipschitzWith L g) (u v : ℝ) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun t => f t*g t) (Icc u v) := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc u v) hf.continuous.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc u v) hg.continuous.continuousOn
  refine ⟨⟨|A| * L + K * |B|,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [dist_eq_norm,show f x*g x-f y*g y = f x*(g x-g y)+(f x-f y)*g y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← dist_eq_norm,← dist_eq_norm]
  refine (add_le_add (mul_le_mul ((hA x hx).trans (le_abs_self A)) (hg.dist_le_mul x y)
      dist_nonneg (abs_nonneg _))
    (mul_le_mul (hf.dist_le_mul x y) ((hB y hy).trans (le_abs_self B))
      (norm_nonneg _) (by positivity))).trans_eq ?_
  simp only [NNReal.coe_mk]
  ring

private theorem density {F : ℝ → ℝ} (hi : Integrable F γ) :
    Integrable (fun t => gaussianPDFReal 0 1 t * F t) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun t => gaussianPDF_lt_top)] at hi
  simpa only [toReal_gaussianPDF,smul_eq_mul] using hi

def slice (l : s.Shift B D h) (hr : s.rotate B D) (hm : Measurable B)
    (hb : Integrable (fun z => B z ^ 2) μ) (hd : Integrable (fun z => D z h) μ)
    (hmiddle : Integrable (fun z => N z * (Y z * B z)) μ)
    (hleft : Integrable (fun z => Y z * D z h) μ)
    (hright : Integrable (fun z => N z * D z (V z)) μ) :
    Slice μ B Y N (fun z => D z h) (fun z => D z (V z)) where
  α := s.α
  ν := s.ν
  sample := s.sample
  meas := s.law.measurable
  law := s.law.map_eq
  y := s.y
  disjoint := Measure.ae_ae_of_ae_prod s.disjoint
  line := l.line
  version := l.version
  continuous := l.lip.mono fun _ ha => ha.choose_spec.continuous
  partialD := l.partialD
  bound := l.bound
  lip := l.lip.mono fun _ ha => lip_product FixedMass.lipschitzWith_standardGaussian_density ha.choose_spec
  finite := ((s.law.integrable_comp hd.aestronglyMeasurable).mpr hd).prod_right_ae.mono
    fun _ ha => density ha
  primitive := s.primitive hr hm hb
  coord := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (s.disjoint.mono fun _ hp => hp.2))
  middle := hmiddle
  left := hleft
  right := hright

end Region
end Critical.Tangent
