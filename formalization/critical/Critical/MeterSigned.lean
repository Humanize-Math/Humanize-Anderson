import Critical.MeterFatou

/-! A signed first moment is enough. Center the derivative extended
by zero off the good set, and only its variance enters the truncation
error. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology
open scoped ENNReal
set_option maxHeartbeats 450000
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x v : E} {f : E → Ω → ℝ} {M T : ℝ}


private theorem centered {F : Ω → ℝ} (hi : Integrable F μ) (hq : Integrable (fun z => F z^2) μ) :
    let a := ∫ z, F z ∂μ
    Integrable (fun z => (a-F z)^2) μ ∧
    (∫ z, (a-F z)^2 ∂μ) ≤ ∫ z, F z^2 ∂μ := by
  let a := ∫ z, F z ∂μ
  have he : (fun z => (a-F z)^2) = fun z => a^2 - 2*a*F z + F z^2 :=
    funext fun _ => by ring
  change Integrable (fun z => (a-F z)^2) μ ∧
    (∫ z, (a-F z)^2 ∂μ) ≤ ∫ z, F z^2 ∂μ
  have hh : Integrable (fun z => a^2-2*a*F z) μ := (integrable_const (a^2)).sub (hi.const_mul (2*a))
  rw [he]
  refine ⟨hh.add hq,?_⟩
  rw [integral_add hh hq,integral_sub (integrable_const _) (hi.const_mul _),
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul]
  change a^2-2*a*a+_ ≤ _
  linarith only [sq_nonneg a]

theorem SquareSecants.signed {S : Set Ω} {d : Ω → ℝ}
    (h : SquareSecants μ f x v M) (hm : MeasurableSet S)
    (hr : ∀ p : ℕ → E × ℝ, Tendsto p atTop (offsets x) →
      ∀ᵐ z ∂μ.restrict S, Tendsto (fun n => change f v (p n) z) atTop (𝓝 (d z))) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∫ z, Z z ∂μ) = 0 ∧
      Integrable (fun z => Z z^2) μ ∧ (∫ z, Z z^2 ∂μ) ≤ M ∧
      IntegrableOn (fun z => |d z+Z z|) S μ ∧
      (∫ z in S, |d z+Z z| ∂μ) ≤ |∫ z in S, d z ∂μ| := by
  obtain ⟨hi,hq,hb⟩ := h.slope hr
  let F := S.indicator d
  let a := ∫ z, F z ∂μ
  have hu : Integrable F μ := integrable_indicator_iff hm |>.mpr hi
  have he : (fun z => F z^2) = S.indicator (fun z => d z^2) := by
    funext z
    by_cases hz : z ∈ S <;> simp [F,hz]
  have hv : Integrable (fun z => F z^2) μ := by
    rw [he]
    exact (integrable_indicator_iff hm).mpr hq
  obtain ⟨hp,hl⟩ := centered hu hv
  refine ⟨fun z => a-F z,(integrable_const _).sub hu,?_,hp,hl.trans ?_,?_,?_⟩
  · rw [integral_sub (integrable_const _) hu,integral_const,Measure.real,measure_univ,
      ENNReal.toReal_one,one_smul]
    exact sub_self _
  · rw [he,integral_indicator hm]
    exact hb
  · exact (hi.add ((integrable_const a).sub hu).integrableOn).abs
  · have hh : (fun z => |d z+(a-F z)|) =ᵐ[μ.restrict S] fun _ => |a| := by
      filter_upwards [ae_restrict_mem hm] with z hz
      simp only [F,indicator_of_mem hz]
      congr 1
      ring
    rw [integral_congr_ae hh,setIntegral_const,smul_eq_mul,← integral_indicator hm]
    have hu' : μ.real S ≤ 1 := by
      simpa only [Measure.real,measure_univ,ENNReal.toReal_one] using measureReal_mono (μ := μ) (subset_univ S)
    exact mul_le_of_le_one_left (abs_nonneg _) hu'

end Critical.Tangent
