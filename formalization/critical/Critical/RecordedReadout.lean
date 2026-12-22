import Critical.Meter
import Critical.MaskedCost
import Critical.Measurements

/-! Section 14. The readout is measured at the cap of the same
insertion chain as the physical law. The Bernoulli node budgets use
only the portion beyond the observation radius. -/
noncomputable section
namespace Critical.Readout
open Filter Topology MeasureTheory Finset FixedMass PAM4D
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {c D a : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ} {b : Activation r}
  {x : Record.Band φ W (scale i) D r.t a} {record : ℝ}

def Observed (b : Activation r) (y : Meter r i x) (record : ℝ) : Prop :=
  record = -((s.data i).b^(1/4:ℝ))*reading s i (normalProduct P)
    (x.atLayer x.layers.k).A ∧
  x.layers.loss.K ≤ b.C ∧
  ∀ j ∈ range (s.data i).n, ∀ k ∈ range (s.data i).n,
    ∀ l, y.m ≤ l → l < x.layers.k → ∃ q : ActiveRadius s.β (scale i),
    ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (MaskedCell b i q
      (maskedMean s i (normalProduct P) x.layers l (j+1) (k+1)) t)

theorem Meter.nodes (y : Meter r i x) (h : Observed b y record)
    (hlog : Real.log 10 ≤ 4*(r.t*scale i)) (hradius : 2*(r.t*scale i) ≤ -Real.log (s.r i))
    (hact : ∀ {ν ρ : ProbabilityMeasure (Ω × ℝ)} {F G : Ω × ℝ → ℝ},
      ActiveLift b i ν ρ F G → Nonempty (ExtraLift ν ρ F G (r.liftCost i))) :
    Nonempty (NodeData (Ω × ℝ) r i (x.p.law φ W) record) := by
  obtain ⟨E,hm,hp,hg⟩ := y.source.recover hlog hradius
  have hl (j) (hj : j ∈ range (s.data i).n) (k) (hk : k ∈ range (s.data i).n) :
      Nonempty (MaskedLift b i (normalProduct P) x.layers y.m (j+1) (k+1)) :=
    MaskedLift.of_cells (mul_le_mul_of_nonneg_right h.2.1 (scale_pos i).le)
      (h.2.2 j hj k hk)
  exact ⟨{
    ν := normalProduct P
    ρ := normalProduct P
    kernel := x.spec.model.X
    measurable := x.spec.model.measurable
    law := x.spec.model.law
    left := y.left.A
    right := (x.atLayer x.layers.k).A
    left_aux := y.ends.left_aux
    right_aux := y.ends.right_aux
    final := y.ends.final
    normalization := h.1
    positive := fun j hj k hk => hact ((hl j hj k hk).some.active y.distance.stop)
    bad := E
    bad_meas := hm
    rare := hp
    good := hg }⟩

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def RecordedTrials (b : Activation r) : Prop :=
  ∀ (k : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
    Tendsto k atTop S.cutoff → Tendsto a atTop (𝓝 m) →
    ∀ᶠ i in atTop, ∀ᶠ n in atTop, ∃ (D h : ℝ) (x : Record.Band φ W (scale i) D r.t h)
      (y : Meter r i x), x.p.law φ W = e (S.coarse i (S.data (k n) (a n) i)) ∧
      Observed b y (S.mass i (S.data (k n) (a n) i))

def RecordedMeasurements (e : X ≃ₜ Law) (S : Scheme Cutoff K X) (c : ℝ)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) : Prop :=
  ∃ (s : Schedule c) (r : Rates s.budget) (b : Activation (s := s) r),
    Choice s r ∧ RecordedTrials e S φ W b

variable {e S φ W}

omit [TopologicalSpace K] in
theorem RecordedTrials.nodes (z : Choice s r) (h : RecordedTrials e S φ W b) :
    Nonempty (DampedNodes e S c (Ω × ℝ)) := by
  refine ⟨Readout.toNodes e S r (Ω × ℝ) ?_⟩
  intro k a m hk ha
  filter_upwards [z.eventually,b.eventually (Ω × ℝ),h k a m hk ha] with i hi hb hn
  filter_upwards [hn] with n hx
  obtain ⟨D,t,x,y,hl,hr⟩ := hx
  rw [← hl]
  exact y.nodes hr hi.1 hi.2 (fun p => hb p)

def RecordedMeasurements.toNodes (h : RecordedMeasurements e S c φ W) :
    DampedNodes e S c (Ω × ℝ) :=
  Classical.choice (by
    obtain ⟨s,r,b,hx,ht⟩ := h
    exact ht.nodes hx)

end Critical.Readout
