import Critical.ReadMass
import Critical.Bands
import Critical.Residues

/-! Theorem 1.1 and the mass-recovery identity. The hypothesis types
are deliberately public so the analytic obligations can be inspected. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- The window statement without the hypotheses used in its proof. -/
def Theorem11 (u : ℝ) : Prop :=
  ∃ ν : ℝ → Law, WindowLimit φ W u ν ∧ ∀ t : ℝ, 0 < t → InOrder φ W u ν t

theorem center_well_defined (i : Cutoff)
    (hs : ∀ᵐ r ∂(restLaw φ W i : Measure FieldSample), Nonempty (ResolventSeries i r)) :
    let w := weight (score ∘ physicalLaw φ W i)
    Integrable w ∧ Integrable (fun x => x * w x) ∧ 0 < ∫ x, w x := by
  have h : Profile (score ∘ physicalLaw φ W i) :=
    ⟨finite_continuous φ W i, finite_positive φ W i,
      fixed_cutoff_decay φ W i (hs.mono fun _ hr => ⟨hr.some.spectral⟩)⟩
  exact ⟨h.integrable_weight,h.integrable_moment,h.mass_pos⟩

theorem unique_law {u : ℝ} {ν ρ : ℝ → Law}
    (hν : WindowLimit φ W u ν) (hρ : WindowLimit φ W u ρ) : ν = ρ := by
  funext m
  exact tendsto_nhds_unique (hν.weak m) (hρ.weak m)

set_option maxHeartbeats 800000 in
/-- Follow any family of deterministic choices. The two small errors
can have unrelated rates and neither is assumed monotone. -/
theorem follow_window {u m : ℝ} {ν : ℝ → Law} (h : WindowLimit φ W u ν)
    {J : Type*} {l : Filter J} (i : J → Cutoff) (c : J → ℝ)
    (hε : Tendsto (fun j => (i j).ε) l (𝓝 0))
    (hy : Tendsto (fun j => Cutoff.error u (i j)) l (𝓝 0))
    (hm : Tendsto (fun j => displacement φ W (i j) (c j)) l (𝓝 m)) :
    Tendsto (fun j => physicalLaw φ W (i j) (c j)) l (𝓝 (ν m)) := by
  have hi := (Cutoff.tendsto_iff (i := i) (l := l) (u := u)).mpr ⟨hε,hy⟩
  have hs := (window_spec φ W (z := fun j => (i j,c j)) (k := l) (u := u) (l := 𝓝 m)).mpr
    ⟨hi,hm⟩
  simpa only [Function.comp_def, actual] using (h.weak m).comp hs

set_option maxHeartbeats 800000 in
theorem follow_escape {u : ℝ} {ν : ℝ → Law} (h : WindowLimit φ W u ν)
    {J : Type*} {l : Filter J} (i : J → Cutoff) (c : J → ℝ)
    (hε : Tendsto (fun j => (i j).ε) l (𝓝 0))
    (hy : Tendsto (fun j => Cutoff.error u (i j)) l (𝓝 0))
    (hm : Tendsto (fun j => |displacement φ W (i j) (c j)|) l atTop)
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun j => (P : Measure Ω).real
      {ω | δ ≤ ‖to94 (kernel φ W (i j) (c j) ω)‖}) l (𝓝 0) := by
  have hi := (Cutoff.tendsto_iff (i := i) (l := l) (u := u)).mpr ⟨hε,hy⟩
  have hs := (window_spec φ W (z := fun j => (i j,c j)) (k := l) (u := u)
    (l := comap abs atTop)).mpr ⟨hi,tendsto_comap_iff.mpr hm⟩
  simpa only [Function.comp_def] using (h.escape δ hd).comp hs

variable {K X : Type*} [TopologicalSpace K] [CompactSpace K] [FirstCountableTopology K]
    [MetricSpace X] [CompleteSpace X] (e : X ≃ₜ Law) (S : Scheme Cutoff K X)
    {u : ℝ} {U : Type*} [MeasurableSpace U] {Q : ProbabilityMeasure U}

/-- Conditional conclusion of §16. No estimate about a limiting law
is among the arguments. -/
theorem theorem_1_1_of_estimates (h : LocalEstimates φ W e S u Q)
    (b : ∀ t : ℝ, 0 < t → t < 16 → BandEstimates φ W e u t) :
    Theorem11 φ W u :=
  critical_window_of_local_estimates φ W e S h
    (fun t ht ht' => (b t ht ht').fourierTails ht ht')

end Critical
