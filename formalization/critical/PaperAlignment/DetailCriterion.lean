import PaperAlignment.BoundedLocal

/-! Theorem 2.1, including the physical mass origin. The first four
estimates suffice for uniqueness, escape and a non-Gaussian test.
The fifth estimate occurs only under an implication. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {K X : Type*} [TopologicalSpace K] [MetricSpace X]
  [CompactSpace K] [FirstCountableTopology K] {u : ℝ}

def CriterionResult (u : ℝ) (ν : ℝ → Law) (E : Prop) : Prop :=
  (∀ m, Tendsto (actual φ W) (window φ W u (𝓝 m)) (𝓝 (ν m))) ∧
  (∀ m, QuadraticNonGaussian (ν m)) ∧
  (E → Function.Injective ν) ∧
  ∀ δ : ℝ, 0 < δ → Tendsto (fun z : Cutoff × ℝ =>
    (P : Measure Ω).real {ω | δ ≤ ‖to94 (kernel φ W z.1 z.2 ω)‖}) (offWindow φ W u) (𝓝 0)

theorem physical_criterion [CompleteSpace X] (e : X ≃ₜ Law) (S : Scheme Cutoff K X)
    (hcut : S.cutoff = Cutoff.approach u)
    (hlaw : ∀ i c, e (S.law i c) = physicalLaw φ W i c)
    (hwidth : S.width = Cutoff.width)
    (h : S.Estimates (score ∘ e) (fun f => testLaw f ∘ e) u) :
    ∃! ν, CriterionResult φ W u ν S.Readout := by
  have he (i : Cutoff) : (score ∘ e) ∘ S.law i = score ∘ physicalLaw φ W i := by
    funext c
    simp [hlaw]
  have hd : S.Detector (score ∘ e) (fun f => testLaw f ∘ e) := by
    refine ⟨score_cont.comp e.continuous,fun μ hμ => score_positive (e μ) hμ,fun i => ?_⟩
    rw [he i]
    refine ⟨(finite_bounds φ W i).1,fun x => ?_⟩
    rw [Function.comp_apply,hlaw]
    exact (finite_bounds φ W i).2 x
  have hloc (i : Cutoff) (c : ℝ) :
      S.location (score ∘ e) i c = displacement φ W i c := by
    rw [Scheme.location, Scheme.reference, he, hwidth, Cutoff.normalized]
    rfl
  have hne : ∃ i : ℕ → Cutoff, Tendsto i atTop S.cutoff := by
    rw [hcut]
    exact Cutoff.exists_sequence u
  obtain ⟨ν,hν,hng,hinj⟩ := S.criterion _ _ hd h hne
  suffices hh : CriterionResult φ W u (e ∘ ν) S.Readout by
    refine ⟨_,hh,?_⟩
    intro ρ hρ
    funext m
    exact tendsto_nhds_unique (hρ.1 m) (hh.1 m)
  refine ⟨?_,fun m => unscale_test (hng m),fun hr => e.injective.comp (hinj hr),?_⟩
  · intro m
    have hw := (window_spec φ W).mp (show Tendsto id (window φ W u (𝓝 m))
      (window φ W u (𝓝 m)) from tendsto_id)
    have ht := S.full_limit _ hν (i := Prod.fst) (c := Prod.snd)
      (l := window φ W u (𝓝 m)) (m := m) (hcut.symm ▸ hw.1)
      (by simp_rw [hloc]; exact hw.2)
    simpa only [Function.comp_def, hlaw, actual] using (e.continuous.tendsto _).comp ht
  · intro δ hδ
    have hw := (window_spec φ W).mp (show Tendsto id (window φ W u (comap abs atTop))
      (window φ W u (comap abs atTop)) from tendsto_id)
    have ht := S.full_escape _ hν (i := Prod.fst) (c := Prod.snd)
      (l := window φ W u (comap abs atTop)) (hcut.symm ▸ hw.1)
      (by simp_rw [hloc]; exact tendsto_comap_iff.mp hw.2)
    have hs : Tendsto (fun z => score (actual φ W z)) (offWindow φ W u) (𝓝 0) := by
      simpa only [Function.comp_def, hlaw, actual, offWindow] using ht
    have hp := escape_probability (μ := actual φ W) hs hδ
    have hm : MeasurableSet {x : Fourier | δ ≤ ‖to94 x‖} :=
      measurableSet_le measurable_const (lower_continuous _).norm.measurable
    simp only [actual, physicalLaw, ProbabilityMeasure.toMeasure_map, Measure.real,
      Measure.map_apply (kernel_measurable φ W _ _) hm] at hp
    exact hp

theorem Paper.BL.criterion (S : Scheme Cutoff K (Paper.BL.Laws Fourier))
    (hcut : S.cutoff = Cutoff.approach u)
    (hlaw : ∀ i c, Paper.BL.homeo (S.law i c) = physicalLaw φ W i c)
    (hwidth : S.width = Cutoff.width)
    (h : S.Estimates (score ∘ Paper.BL.homeo) (fun f => testLaw f ∘ Paper.BL.homeo) u) :
    ∃! ν, CriterionResult φ W u ν S.Readout := by
  letI := levyProkhorov_complete Fourier
  exact physical_criterion φ W Paper.BL.homeo S hcut hlaw hwidth h

end Critical
