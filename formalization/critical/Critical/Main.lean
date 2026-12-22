import Critical.Physical
import Critical.Criterion

/-!
Critical window for a fixed mollifier. The theorem below states explicitly
the remaining finite-cutoff inputs for the physical operator. In particular
the terminal law is never allowed to be a freely chosen comparison law.
-/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal InnerProductSpace FixedMass NNReal
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A non-Gaussian smooth quadratic form with the scalar multiplier removed. -/
def QuadraticNonGaussian (μ : Law) : Prop :=
  ∃ (f : UnitTorusL2) (L : Fourier →L[ℝ] ℝ), SmoothReal f ∧
    (∀ R : UnitTorusOperator, L (kernel16 R) = (⟪f, R f⟫_ℂ).re) ∧
    ∀ (m : ℝ) (v : ℝ≥0), (μ : Measure Fourier).map L ≠ gaussianReal m v

theorem unscale_test {μ : Law} (h : NonGaussian testLaw μ) :
    QuadraticNonGaussian μ := by
  obtain ⟨⟨L, f,a,hf,hL⟩,hne⟩ := h
  by_cases ha : a = 0
  · subst a
    refine ⟨0,L,?_,?_,hne⟩
    · constructor
      · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx
        rw [hx]; rfl
      · intro n
        simp
        exact summable_zero
    · intro R
      simp [hL]
  let M := a⁻¹ • L
  refine ⟨f,M,hf,?_,?_⟩
  · intro R
    simp [M, hL, ha]
  · intro m v heq
    have hc := congrArg (Measure.map (fun x : ℝ => a*x)) heq
    rw [Measure.map_map (show Measurable (fun x : ℝ => a*x) from
      measurable_const.mul measurable_id) M.continuous.measurable,
      gaussianReal_map_const_mul] at hc
    have hcomp : (fun x : ℝ => a*x) ∘ M = L := by
      funext x
      simp [M, ← mul_assoc, ha]
    rw [hcomp] at hc
    exact hne _ _ hc

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def displacement (i : Cutoff) (c : ℝ) :=
  i.length ^ (1/4 : ℝ) * (c - referenceMass φ W i)

/-- Joint filter over all deterministic choices of cutoff, strength and mass.
It encodes both little-o conditions, with no speed imposed on either. -/
def window (u : ℝ) (l : Filter ℝ) : Filter (Cutoff × ℝ) :=
  comap (fun z => (z.1, displacement φ W z.1 z.2)) (Cutoff.approach u ×ˢ l)

def offWindow (u : ℝ) := window φ W u (comap abs atTop)

def actual (z : Cutoff × ℝ) := physicalLaw φ W z.1 z.2

instance window_countable (u : ℝ) (l : Filter ℝ) [l.IsCountablyGenerated] :
    (window φ W u l).IsCountablyGenerated := by
  unfold window Cutoff.approach
  infer_instance

theorem window_spec {J : Type*} {k : Filter J} {z : J → Cutoff × ℝ} {u : ℝ} {l : Filter ℝ} :
    Tendsto z k (window φ W u l) ↔
      Tendsto (fun j => (z j).1) k (Cutoff.approach u) ∧
      Tendsto (fun j => displacement φ W (z j).1 (z j).2) k l := by
  rw [window, tendsto_comap_iff]
  exact ⟨fun h => ⟨h.fst,h.snd⟩, fun h => h.1.prodMk h.2⟩

instance window_neBot (u m : ℝ) : (window φ W u (𝓝 m)).NeBot := by
  obtain ⟨i,hi⟩ := Cutoff.exists_sequence u
  let z : ℕ → Cutoff × ℝ := fun n => (i n, referenceMass φ W (i n) + (i n).width * m)
  have ht : Tendsto z atTop (window φ W u (𝓝 m)) := by
    refine (window_spec φ W).mpr ⟨hi,?_⟩
    have he (n : ℕ) : displacement φ W (z n).1 (z n).2 = m := by
      change displacement φ W (i n) (referenceMass φ W (i n) + (i n).width * m) = m
      rw [displacement, ← Cutoff.normalized, add_sub_cancel_left, mul_div_cancel_left₀ _
        (i n).width_pos.ne']
    simp_rw [he]
    exact tendsto_const_nhds
  exact ht.neBot

/- A complete metric presentation X of the weak topology on probability
laws. The choice of metric matters for the quantitative estimates. -/
variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)

structure PhysicalEstimates (u : ℝ) : Prop where
  cutoff : S.cutoff = Cutoff.approach u
  law : ∀ i c, e (S.law i c) = physicalLaw φ W i c
  width : S.width = Cutoff.width
  finite : S.Estimates (score ∘ e) (fun f => testLaw f ∘ e) u
  readout : S.Readout

structure WindowLimit (u : ℝ) (ν : ℝ → Law) : Prop where
  weak : ∀ m, Tendsto (actual φ W) (window φ W u (𝓝 m)) (𝓝 (ν m))
  nonGaussian : ∀ m, QuadraticNonGaussian (ν m)
  distinct : Function.Injective ν
  escape : ∀ δ : ℝ, 0 < δ → Tendsto (fun z : Cutoff × ℝ =>
    (P : Measure Ω).real {ω | δ ≤ ‖to94 (kernel φ W z.1 z.2 ω)‖}) (offWindow φ W u) (𝓝 0)
  centerValid : ∀ᶠ i in Cutoff.approach u,
    let w := weight (score ∘ physicalLaw φ W i)
    Integrable w ∧ Integrable (fun x => x * w x) ∧ 0 < ∫ x, w x

variable {u : ℝ}

theorem finite_bounds (i : Cutoff) :
    Continuous (score ∘ physicalLaw φ W i) ∧
      ∀ x, score (physicalLaw φ W i x) ∈ Set.Ioc (0:ℝ) 1 := by
  refine ⟨finite_continuous φ W i, fun x => ⟨finite_positive φ W i x, ?_⟩⟩
  have h := integral_mono (detector_integrable (physicalLaw φ W i x))
    (integrable_const (1:ℝ)) (fun y => (le_abs_self (detector y)).trans (detector_bound y))
  simpa [score] using h

theorem PhysicalEstimates.detectorData (h : PhysicalEstimates φ W e S u) :
    S.Detector (score ∘ e) (fun f => testLaw f ∘ e) := by
  refine ⟨score_cont.comp e.continuous, fun μ hμ => score_positive (e μ) hμ, fun i => ?_⟩
  have he : (score ∘ e) ∘ S.law i = score ∘ physicalLaw φ W i := by
    funext b
    simp [h.law]
  refine ⟨he.symm ▸ (finite_bounds φ W i).1,fun x => ?_⟩
  rw [Function.comp_apply,h.law]
  exact (finite_bounds φ W i).2 _

theorem PhysicalEstimates.detection (h : PhysicalEstimates φ W e S u) :
    S.Detection (score ∘ e) := by
  have hd := PhysicalEstimates.detectorData φ W e S h
  exact ⟨hd.cont,hd.finite,fun _ μ hp => hd.positive μ
    (S.nonGaussian _ h.finite.approximation h.finite.test hp),h.finite.escape⟩

theorem location_exact (h : PhysicalEstimates φ W e S u) (i : Cutoff) (c : ℝ) :
    S.location (score ∘ e) i c = displacement φ W i c := by
  have he : (score ∘ e) ∘ S.law i = score ∘ physicalLaw φ W i := by
    funext b
    simp [h.law]
  rw [Scheme.location, Scheme.reference, he, h.width, Cutoff.normalized]
  rfl

theorem critical_window_16 [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]
    (h : PhysicalEstimates φ W e S u) : ∃ ν, WindowLimit φ W u ν := by
  have hd := PhysicalEstimates.detectorData φ W e S h
  have hne : ∃ i : ℕ → Cutoff, Tendsto i atTop S.cutoff := by
    rw [h.cutoff]
    exact Cutoff.exists_sequence u
  obtain ⟨ν,hν,hng,hinj⟩ := S.criterion _ _ hd h.finite hne
  refine ⟨e ∘ ν,?_,fun m => unscale_test (hng m), e.injective.comp (hinj h.readout),?_,?_⟩
  · intro m
    have hw := (window_spec φ W).mp (show Tendsto id (window φ W u (𝓝 m))
      (window φ W u (𝓝 m)) from tendsto_id)
    have ht := S.full_limit _ hν (i := Prod.fst) (c := Prod.snd)
      (l := window φ W u (𝓝 m)) (m := m) (h.cutoff.symm ▸ hw.1)
      (by simp_rw [location_exact φ W e S h]; exact hw.2)
    simpa only [Function.comp_def, h.law, actual] using (e.continuous.tendsto _).comp ht
  · intro δ hδ
    have hw := (window_spec φ W).mp (show Tendsto id (window φ W u (comap abs atTop))
      (window φ W u (comap abs atTop)) from tendsto_id)
    have ht := S.full_escape _ hν (i := Prod.fst) (c := Prod.snd)
      (l := window φ W u (comap abs atTop)) (h.cutoff.symm ▸ hw.1)
      (by simp_rw [location_exact φ W e S h]; exact tendsto_comap_iff.mp hw.2)
    have hs : Tendsto (fun z => score (actual φ W z)) (offWindow φ W u) (𝓝 0) := by
      simpa only [Function.comp_def, h.law, actual, offWindow] using ht
    have hp := escape_probability (μ := actual φ W) hs hδ
    have hm : MeasurableSet {x : Fourier | δ ≤ ‖to94 x‖} :=
      measurableSet_le measurable_const (lower_continuous _).norm.measurable
    simp only [actual, physicalLaw, ProbabilityMeasure.toMeasure_map, Measure.real,
      Measure.map_apply (kernel_measurable φ W _ _) hm] at hp
    exact hp
  · haveI : S.cutoff.IsCountablyGenerated := by rw [h.cutoff]; unfold Cutoff.approach; infer_instance
    have hv := S.eventually_valid _ h.finite.approximation
      (S.rigidity h.finite.approximation h.finite.comparison)
      (PhysicalEstimates.detection φ W e S h)
    rw [h.cutoff] at hv
    filter_upwards [hv] with i hi
    have he : (score ∘ e) ∘ S.law i = score ∘ physicalLaw φ W i := by
      funext b
      simp [h.law]
    rw [← he]
    exact hi

end Critical
