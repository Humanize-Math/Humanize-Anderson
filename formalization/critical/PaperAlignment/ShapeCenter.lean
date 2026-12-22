import Critical.KernelFamily

/-! The limiting detector at its own reference mass. Its half-height
barycenter is exactly zero and no nonzero translate has this property. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

variable {u : ℝ} {ν : ℝ → Law}

theorem positive {μ : Law} (h : QuadraticNonGaussian μ) : 0 < score μ := by
  obtain ⟨f,L,hf,he,hn⟩ := h
  apply score_positive
  refine ⟨⟨L,f,1,hf,fun R => by rw [he,one_mul]⟩,fun m v => ?_⟩
  rw [testLaw,ProbabilityMeasure.toMeasure_map]
  exact hn m v

theorem escape (h : WindowLimit φ W u ν) :
    Tendsto (score ∘ actual φ W) (offWindow φ W u) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2
  have hd : 0 < δ := half_pos hε
  filter_upwards [(h.escape δ hd).eventually (gt_mem_nhds hd)] with z hz
  let k := kernel φ W z.1 z.2
  let s := {ω | δ ≤ ‖to94 (k ω)‖}
  have hm : Measurable k := kernel_measurable φ W z.1 z.2
  have hs : MeasurableSet s := measurableSet_le measurable_const
    (((show Continuous to94 from lower_continuous _).measurable.comp hm).norm)
  have hk : Integrable (fun ω => detector (k ω)) (P : Measure Ω) :=
    (integrable_const (1:ℝ)).mono' (detector_cont.measurable.comp hm).aestronglyMeasurable
      (.of_forall fun _ => detector_bound _)
  have hb : ∀ ω, detector (k ω) ≤ δ + s.indicator (fun _ => (1:ℝ)) ω := by
    intro ω
    by_cases hw : ω ∈ s
    · rw [Set.indicator_of_mem hw]
      exact ((le_abs_self _).trans (detector_bound _)).trans (le_add_of_nonneg_left hd.le)
    rw [Set.indicator_of_not_mem hw,add_zero]
    have hw' : ‖to94 (k ω)‖ < δ := not_le.mp hw
    rw [detector,div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (to94 (k ω))]
  have hi := integral_mono hk ((integrable_const δ).add
    ((integrable_const (1:ℝ)).indicator hs)) hb
  simp only [Pi.add_apply] at hi
  rw [integral_add (integrable_const δ) ((integrable_const (1:ℝ)).indicator hs),
    integral_indicator hs,integral_const,setIntegral_const,show (P : Measure Ω).real Set.univ = 1 by simp [Measure.real],one_smul,
    smul_eq_mul,mul_one] at hi
  change dist (score (physicalLaw φ W z.1 z.2)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (finite_positive φ W z.1 z.2).le]
  rw [score_eq]
  exact hi.trans_lt ((add_lt_add_left hz δ).trans_eq (add_halves ε))

def atMass (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff) (m : ℝ) :=
  referenceMass φ W i + i.width * m

theorem offset (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff) (m : ℝ) :
    displacement φ W i (atMass φ W i m) = m := by
  rw [atMass,displacement,← Cutoff.normalized,add_sub_cancel_left,
    mul_div_cancel_left₀ _ i.width_pos.ne']

set_option maxHeartbeats 230000 in
theorem centered (h : WindowLimit φ W u ν) :
    Profile (score ∘ ν) ∧ center (score ∘ ν) = 0 := by
  obtain ⟨i,hi⟩ := Cutoff.exists_sequence u
  let Q : ℕ → ℝ → ℝ := fun n m => score (physicalLaw φ W (i n) (atMass φ W (i n) m))
  have hQ (n) : Profile (Q n) := (physical_profile φ W (i n)).affine
    (referenceMass φ W (i n)) (i n).width_pos
  have h0 (n) : center (Q n) = 0 := by
    have hc := center_affine (physical_profile φ W (i n)) (referenceMass φ W (i n)) (i n).width_pos
    rw [referenceMass,sub_self,zero_div] at hc
    exact hc
  have hz {l : Filter ℝ} (m : ℕ → ℝ) (hm : Tendsto m atTop l) :
      Tendsto (fun n => (i n,atMass φ W (i n) (m n))) atTop (window φ W u l) := by
    refine (window_spec φ W).mpr ⟨hi,?_⟩
    simp only [offset]
    exact hm
  have hw (m : ℕ → ℝ) (x : ℝ) (hm : Tendsto m atTop (𝓝 x)) :
      Tendsto (fun n => Q n (m n)) atTop (𝓝 (score (ν x))) := by
    have H := (score_cont.tendsto (ν x)).comp ((h.weak x).comp (hz m hm))
    simpa only [Q,Function.comp_def,actual] using H
  have he (m : ℕ → ℝ) (hm : Tendsto (fun n => |m n|) atTop atTop) :
      Tendsto (fun n => Q n (m n)) atTop (𝓝 0) := by
    have H := (escape h).comp (hz (l := comap abs atTop) m (tendsto_comap_iff.mpr hm))
    simpa only [Q,Function.comp_def,actual] using H
  obtain ⟨hp,hl⟩ := tendsto_center_moving (P := score ∘ ν) (Q := Q) hQ
    (fun m => positive (h.nonGaussian m))
    hw he
  simp only [h0] at hl
  exact ⟨hp,tendsto_nhds_unique hl tendsto_const_nhds⟩

end Critical.Shape
