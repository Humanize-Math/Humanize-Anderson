import PaperAlignment.VaryEndpointLimit
import Critical.KernelFamily

/-! Restore detector convergence from the escape-in-probability clause of
the theorem and verify that the limiting law is centered in its own units. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000

theorem score_bound (μ : Law) {δ : ℝ} (hd : 0 < δ) :
    score μ ≤ δ + (μ : Measure Fourier).real {x | δ ≤ ‖to94 x‖} := by
  let S := {x : Fourier | δ ≤ ‖to94 x‖}
  have hs : MeasurableSet S := measurableSet_le measurable_const (lower_continuous _).norm.measurable
  have hi := (integrable_const (μ := (μ:Measure Fourier)) (1:ℝ)).indicator hs
  have he : (∫ x, δ + S.indicator (fun _ => (1:ℝ)) x ∂(μ:Measure Fourier)) =
      δ + (μ:Measure Fourier).real S := by
    rw [integral_add (integrable_const _) hi,integral_indicator hs]
    simp
  refine (integral_mono (detector_integrable μ) ((integrable_const δ).add hi) ?_).trans_eq he
  intro x
  change detector x ≤ δ + S.indicator (fun _ => (1:ℝ)) x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact (le_abs_self _).trans ((detector_bound x).trans (le_add_of_nonneg_left hd.le))
  · rw [Set.indicator_of_not_mem hx,add_zero]
    have h : ‖to94 x‖ < δ := lt_of_not_ge hx
    rw [detector,div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (to94 x)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u : ℝ} {ν : ℝ → Law} {i : ℕ → Cutoff} {c : ℕ → ℝ} {m : ℝ}

theorem family_positive (h : KernelFamily φ W u ν) (x : ℝ) : 0 < score (ν x) := by
  by_contra he
  have hz : (fun y : Fourier => y) =ᵐ[(ν x : Measure Fourier)] (fun _ => 0) :=
    score_ae_zero _ he
  have hu : (ν x:Measure Fourier).map id = (ν x:Measure Fourier).map (fun _ => (0 : Fourier)) :=
    Measure.map_congr hz
  rw [Measure.map_const,measure_univ,one_smul] at hu
  exact h.nonconstant x 0 ((Measure.map_id (μ := (ν x:Measure Fourier))).symm.trans hu)

theorem family_escape (h : KernelFamily φ W u ν) (hi : Tendsto i atTop (Cutoff.approach u))
    (hc : Tendsto (fun n => |(c n - referenceMass φ W (i n)) / (i n).width|) atTop atTop) :
    Tendsto (fun n => score (physicalLaw φ W (i n) (c n))) atTop (𝓝 0) := by
  have hw : Tendsto (fun n => (i n,c n)) atTop (offWindow φ W u) := by
    refine (window_spec φ W).mpr ⟨hi,tendsto_comap_iff.mpr ?_⟩
    simp_rw [Cutoff.normalized] at hc
    exact hc
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := (h.windowLimit.escape (ε/2) (half_pos hε)).comp hw
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_pos (finite_positive _ _ _ _)]
  have hs := score_bound (physicalLaw φ W (i n) (c n)) (half_pos hε)
  have hm : MeasurableSet {x : Fourier | ε/2 ≤ ‖to94 x‖} :=
    measurableSet_le measurable_const (lower_continuous _).norm.measurable
  simp only [physicalLaw,ProbabilityMeasure.toMeasure_map,Measure.real,
    Measure.map_apply (kernel_measurable φ W _ _) hm] at hs
  exact hs.trans_lt ((add_lt_add_left hn (ε/2)).trans_eq (add_halves ε))

theorem family_moving (h : KernelFamily φ W u ν) (hi : Tendsto i atTop (Cutoff.approach u))
    (hc : Tendsto (fun n => (c n - referenceMass φ W (i n)) / (i n).width) atTop (𝓝 m)) :
    Tendsto (fun n => physicalLaw φ W (i n) (c n)) atTop (𝓝 (ν m)) := by
  simp_rw [Cutoff.normalized] at hc
  have hw : Tendsto (fun n => (i n,c n)) atTop (window φ W u (𝓝 m)) :=
    (window_spec φ W).mpr ⟨hi,hc⟩
  simpa only [Function.comp_def,actual] using (h.windowLimit.weak m).comp hw

theorem family_orders (h : KernelFamily φ W u ν) (hi : Tendsto i atTop (Cutoff.approach u))
    (hc : Tendsto (fun n => (c n - referenceMass φ W (i n)) / (i n).width) atTop (𝓝 m))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => orderLaw t (physicalLaw φ W (i n) (c n))) atTop (𝓝 (orderLaw t (ν m))) := by
  obtain ⟨μ,_,hμ⟩ := h.orders t ht
  have hw : Tendsto (fun n => (i n,c n)) atTop (window φ W u (𝓝 m)) := by
    simp_rw [Cutoff.normalized] at hc
    exact (window_spec φ W).mpr ⟨hi,hc⟩
  have hh := ((hμ m).1).comp hw
  rw [orderLaw_compatible (hμ m).2.2]
  simpa only [Function.comp_def,← orderLaw_actual ht,actual] using hh

theorem family_profile (h : KernelFamily φ W u ν) :
    Profile (score ∘ ν) ∧ center (score ∘ ν) = 0 := by
  obtain ⟨j,hj⟩ := Cutoff.exists_sequence u
  let b := fun n => referenceMass φ W (j n)
  let d := fun n y => b n + (j n).width*y
  let Q := fun n y => score (physicalLaw φ W (j n) (d n y))
  have hid (n) (x : ℝ) : (d n x - b n) / (j n).width = x := by
    unfold d
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (j n).width_pos.ne']
  have hp (n) : Profile (Q n) := (physical_profile φ W (j n)).affine (b n) (j n).width_pos
  have he (n) : center (Q n) = 0 := by
    have hh := center_affine (physical_profile φ W (j n)) (b n) (j n).width_pos
    exact hh.trans (by change (b n - b n) / _ = 0; simp)
  have hh := tendsto_center_moving (P := score ∘ ν) hp (family_positive h)
    (fun r x hr => (score_cont.tendsto _).comp
      (family_moving h hj (c := fun n => d n (r n)) (by
        change Tendsto (fun n => (d n (r n)-b n)/(j n).width) _ _
        simpa only [hid] using hr)))
    (fun r hr => family_escape h hj (c := fun n => d n (r n)) (by
      change Tendsto (fun n => |(d n (r n)-b n)/(j n).width|) _ _
      simpa only [hid] using hr))
  exact ⟨hh.1,tendsto_nhds_unique hh.2 (by simp_rw [he]; exact tendsto_const_nhds)⟩

end Critical.VaryEndpoint
