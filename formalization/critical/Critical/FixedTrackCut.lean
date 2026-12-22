import Critical.MeterTruncation

/-! A comparison of signed truncations, uniform along a sequence of tests. -/
noncomputable section
namespace Critical.Tangent.Truncation
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 260000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Set Ω} {T δ : ℝ} {a b : ℕ → Ω → ℝ}

theorem cut_diff (T s t : ℝ) : |cut T s-cut T t| ≤ |s-t| := by
  have hh (u v : ℝ) : cut T u - cut T v ≤ |u-v| := by
    unfold cut
    rcases le_total (min T u) (-T) with hu|hu
    · exact (sub_nonpos.mpr ((max_eq_left hu).le.trans (le_max_left _ _))).trans (abs_nonneg _)
    rw [max_eq_right hu]
    refine (sub_le_sub_left (le_max_right _ _) _).trans ?_
    rcases le_total T v with hv|hv
    · rw [min_eq_left hv]
      exact (sub_nonpos.mpr (min_le_left _ _)).trans (abs_nonneg _)
    rw [min_eq_right hv]
    exact (sub_le_sub_right (min_le_right _ _) _).trans (le_abs_self _)
  exact abs_le.mpr ⟨neg_le.mp (by rw [neg_sub,abs_sub_comm];exact hh _ _),hh _ _⟩

theorem uniform_cut (hs : MeasurableSet S) (ht : 0 < T) (he : 0 < δ)
    (hx : μ.real Sᶜ*T ≤ δ)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (hb : ∀ n, AEStronglyMeasurable (b n) μ)
    (hh : ∀ᵐ z ∂μ.restrict S, Tendsto (fun n => a n z-b n z) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, |(∫ z, cut T (a n z) ∂μ)-(∫ z, cut T (b n z) ∂μ)| ≤ 3*δ := by
  let F (n : ℕ) (z : Ω) := cut T (a n z) - cut T (b n z)
  have hi (n) : Integrable (F n) μ := (finite ht (ha n)).sub (finite ht (hb n))
  have hl (n z) : ‖F n z‖ ≤ 2*T := by
    rw [Real.norm_eq_abs]
    exact (abs_sub ..).trans ((add_le_add (bound ht _) (bound ht _)).trans_eq (two_mul _).symm)
  have hu : Tendsto (fun n => ∫ z in S, F n z ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ:=μ.restrict S)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2*T)
      (fun n => (hi n).integrableOn.aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall (hl n)) ?_
    filter_upwards [hh] with z hz
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => cut_diff T (a n z) (b n z))
      (by simpa only [abs_zero] using hz.abs)
  filter_upwards [Metric.tendsto_nhds.mp hu δ he] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  have hc : |∫ z in Sᶜ, F n z ∂μ| ≤ 2*δ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (hl n) : ∀ᵐ z ∂μ.restrict Sᶜ, ‖F n z‖ ≤ 2*T)).trans ?_
    rw [Measure.real,Measure.restrict_apply_univ]
    unfold Measure.real at hx
    linarith only [hx]
  rw [← integral_sub (finite ht (ha n)) (finite ht (hb n))]
  change |∫ z,F n z ∂μ| ≤ _
  rw [← integral_add_compl hs (hi n)]
  exact (abs_add_le ..).trans ((add_le_add hn.le hc).trans_eq (by ring))

end Critical.Tangent.Truncation
