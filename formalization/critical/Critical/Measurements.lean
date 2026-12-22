import Critical.ScreenRun
import Critical.NodeReturn
import Critical.NodeChoice
import Critical.NodeActivation

/-!
§14. Compare the same physical pair in the real-axis argument and
the grid of strictly positive damping parameters. All operator norms,
line estimates, exceptional sets and approximation errors used by
the bounded mass observable are derived before varying the fine cutoff.
-/
noncomputable section
namespace Critical.Readout
open Filter Topology MeasureTheory Finset FixedMass PAM4D
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 350000

variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {b : Activation r}
    {Y : Type*} [MeasurableSpace Y] {i : ℕ} {μ : Law} {record : ℝ}

/-- The two endpoints are on the same resampled probability space.
The terminal mass is defined by the undamped constant entry there. -/
structure Experiment (Y : Type*) [MeasurableSpace Y] (b : Activation r) (i : ℕ)
    (μ : Law) (record : ℝ) where
  source : Coupled Y r i μ
  final : Y × ℝ → Hamiltonian
  screening : Screen.Bridge r i (fun ω => (source.z ω).B) final
  recorded : record = -((s.data i).b^(1/4:ℝ))*reading s i (normalProduct source.spec.model.p) final
  levels : ∀ j ∈ range (s.data i).n, ∀ k ∈ range (s.data i).n,
    Nonempty (ActiveLift b i (normalProduct source.spec.model.p) (normalProduct source.spec.model.p)
      (observation s i (fun ω => (source.z ω).B) (j+1) (k+1))
      (observation s i final (j+1) (k+1)))

theorem Experiment.nodes (x : Experiment Y b i μ record)
    (hlog : Real.log 10 ≤ 4*(r.t*scale i)) (hradius : 2*(r.t*scale i) ≤ -Real.log (s.r i))
    (hact : ∀ {ν ρ : ProbabilityMeasure (Y × ℝ)} {F G : Y × ℝ → ℝ},
      ActiveLift b i ν ρ F G → Nonempty (ExtraLift ν ρ F G (r.liftCost i))) :
    Nonempty (NodeData (Y × ℝ) r i μ record) := by
  obtain ⟨E,hm,hp,hg⟩ := x.source.recover hlog hradius
  exact ⟨{
    ν := normalProduct x.source.spec.model.p
    ρ := normalProduct x.source.spec.model.p
    kernel := x.source.spec.model.X
    measurable := x.source.spec.model.measurable
    law := x.source.spec.model.law
    left := fun ω => (x.source.z ω).B
    right := x.final
    left_aux := x.screening.gaps.left_aux
    right_aux := x.screening.gaps.right_aux
    final := x.screening.gaps.final
    normalization := x.recorded
    positive := fun j hj k hk => hact (x.levels j hj k hk).some
    bad := E
    bad_meas := hm
    rare := hp
    good := hg }⟩

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)

def Trials (Y : Type*) [MeasurableSpace Y] (b : Activation r) : Prop :=
  ∀ (k : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
    Tendsto k atTop S.cutoff → Tendsto a atTop (𝓝 m) →
    ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      Nonempty (Experiment Y b i (e (S.coarse i (S.data (k n) (a n) i)))
        (S.mass i (S.data (k n) (a n) i)))

def Measurements (c : ℝ) (Y : Type*) [MeasurableSpace Y] : Prop :=
  ∃ (s : Schedule c) (r : Rates s.budget) (b : Activation (s := s) r),
    Choice s r ∧ Trials e S Y b

variable {e S}

omit [TopologicalSpace K] in
theorem Trials.nodes (x : Choice s r) (h : Trials e S Y b) :
    Nonempty (DampedNodes e S c (Y × ℝ)) := by
  refine ⟨Readout.toNodes e S r (Y × ℝ) ?_⟩
  intro k a m hk ha
  filter_upwards [x.eventually,b.eventually (Y × ℝ),h k a m hk ha] with i hi hb hn
  filter_upwards [hn] with n hx
  exact hx.some.nodes hi.1 hi.2 (fun z => hb z)


def Measurements.toNodes (h : Measurements e S c Y) : DampedNodes e S c (Y × ℝ) :=
  Classical.choice (by
    obtain ⟨s,r,b,hx,ht⟩ := h
    exact ht.nodes hx)

end Critical.Readout
