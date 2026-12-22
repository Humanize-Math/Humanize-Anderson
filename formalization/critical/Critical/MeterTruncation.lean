import Critical.MeterDirections

/-! Local transfer of signed regular-set integrals. A bounded truncation
is taken before passing to the moving-base limit. The regular sets
themselves need no continuity in the base variable. -/
noncomputable section
namespace Critical.Tangent.Truncation
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 260000
variable {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : E} {T M b δ : ℝ} {S : Set Ω}
    {d : Ω → ℝ} {f : E × ℝ → Ω → ℝ}

def cut (T v : ℝ) := max (-T) (min T v)

theorem bound (ht : 0 < T) (v : ℝ) : |cut T v| ≤ T :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem error (ht : 0 < T) (v : ℝ) : |cut T v - v| ≤ v^2/T := by
  rw [le_div_iff₀ ht,cut]
  rcases le_total v (-T) with hl|hl
  · rw [max_eq_left ((min_le_right _ _).trans hl),abs_of_nonneg (sub_nonneg.mpr hl)]
    nlinarith only [sq_nonneg T,sq_nonneg (v+T/2)]
  rcases le_total v T with hu|hu
  · rw [min_eq_right hu,max_eq_right hl,sub_self,abs_zero,zero_mul]
    exact sq_nonneg _
  rw [min_eq_left hu,max_eq_right (by linarith),abs_of_nonpos (sub_nonpos.mpr hu)]
  nlinarith only [sq_nonneg T,sq_nonneg (v-T/2)]

theorem finite (ht : 0 < T) (hm : AEStronglyMeasurable d μ) :
    Integrable (fun z => cut T (d z)) μ := by
  have hc : Continuous (cut T) := by unfold cut;fun_prop
  refine (integrable_const T).mono' (hc.comp_aestronglyMeasurable hm) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact bound ht _

theorem cost (ht : 0 < T) (hd : IntegrableOn d S μ)
    (hi : IntegrableOn (fun z => d z^2) S μ) (hc : (∫ z in S, d z^2 ∂μ) ≤ M) :
    |(∫ z in S, cut T (d z) ∂μ) - (∫ z in S, d z ∂μ)| ≤ M/T := by
  rw [← integral_sub (finite ht hd.aestronglyMeasurable) hd]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((finite ht hd.aestronglyMeasurable).sub' hd).abs (hi.div_const T)
      (fun z => error ht _)).trans ?_)
  rw [integral_div]
  exact div_le_div_of_nonneg_right hc ht.le

structure Regular (μ : Measure Ω) (f : E × ℝ → Ω → ℝ) (x : E) (S : Set Ω)
    (d : Ω → ℝ) (M b : ℝ) : Prop where
  measurable : MeasurableSet S
  rare : μ.real Sᶜ ≤ b
  first : IntegrableOn d S μ
  second : IntegrableOn (fun z => d z^2) S μ
  size : (∫ z in S, d z^2 ∂μ) ≤ M
  samples : ∀ᶠ p in offsets x, AEStronglyMeasurable (f p) μ
  regular : ∀ p : ℕ → E × ℝ, Tendsto p atTop (offsets x) →
    ∀ᵐ z ∂μ.restrict S, Tendsto (fun n => f (p n) z) atTop (𝓝 (d z))

def average (μ : Measure Ω) (f : E × ℝ → Ω → ℝ) (T : ℝ) (p : E × ℝ) :=
  ∫ z, cut T (f p z) ∂μ

theorem Regular.compare (h : Regular μ f x S d M b) (ht : 0 < T) (he : 0 < δ) :
    ∀ᶠ p in offsets x, |average μ f T p - (∫ z in S, d z ∂μ)| ≤ b*T+δ+M/T := by
  have hl : Tendsto (fun p => ∫ z in S, cut T (f p z) ∂μ) (offsets x)
      (𝓝 (∫ z in S, cut T (d z) ∂μ)) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro p hp
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => T) ?_ ?_ (integrable_const _) ?_
    · exact (hp.eventually h.samples).mono fun n hn =>
        (finite ht hn).integrableOn.aestronglyMeasurable
    · refine .of_forall fun n => .of_forall fun z => ?_
      rw [Real.norm_eq_abs]
      exact bound ht _
    exact (h.regular p hp).mono fun z hz => (tendsto_const_nhds.max (tendsto_const_nhds.min hz))
  filter_upwards [h.samples,Metric.tendsto_nhds.mp hl δ he] with p hm hp
  rw [Real.dist_eq] at hp
  have hc : |∫ z in Sᶜ, cut T (f p z) ∂μ| ≤ b*T := by
    refine abs_integral_le_integral_abs.trans ((integral_mono
      (finite ht hm).abs.integrableOn (integrable_const T) (fun _ => bound ht _)).trans ?_)
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right h.rare ht.le
  unfold average
  rw [← integral_add_compl h.measurable (finite ht hm)]
  have he' := cost ht h.first h.second h.size
  exact abs_le.mpr ⟨by linarith only [abs_le.mp he',abs_le.mp hc,abs_le.mp hp.le],
    by linarith only [abs_le.mp he',abs_le.mp hc,abs_le.mp hp.le]⟩

end Critical.Tangent.Truncation
