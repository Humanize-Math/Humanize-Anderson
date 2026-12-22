import Critical.AlarmOneSamples
import Critical.ShortProbeMotion

/-! On every branch use the clipping and stopping rule of the physical shooting experiment. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance alarmCoreOnePathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (q : Chart) {B K C ρ : ℝ}
  (d : LocalPlan (q.rate/2)) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ)
  {r : Contact.Rates} {a z : Method.TailRange}



open Method.Vary Method.MeanPath

structure CoreOnePathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)
    (r : Contact.Rates) (k : ℕ) {b : MassBox φ} (f : ∀ i, Option (Launch W i b)) : Prop where
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  flow : q.Continues φ W u s m B J (r.height φ d.s.β J) k f
  last : q.LastRecord d u
  single : q.SinglePath u
  short : q.CoreSpatial φ W u d B s m mesh
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
      let scope := Method.Half.Domain W φ m q.L B J (4*b.B)
      q.OneReadings φ W B s m u R b.B ∧
      q.OffSteps φ W d B s m mesh align u scope R ∧
      q.OffPairs φ W d B s m mesh align u scope R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m mesh align) B C r

variable {φ W u q d s m mesh align} {k : ℕ} {b : MassBox φ} {f : ∀ i, Option (Launch W i b)}
  {J : ℝ} {e : Method.TailRange}

theorem CoreOnePathTests.core (h : q.CoreOnePathTests φ W u d B J s m mesh align r k f)
    (hL : 0 < q.L) (hd : d.s.β ≤ 10*s.δ)
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) q.L B)
    (hJ : Method.Half.threshold φ q.L B b.B < J)
    (hA : 4*b.B ≤ r.height φ (d.s.β/2) J)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History b (Seed.copy W 0) i)) :
    q.CorePathTests φ W u d B J s m mesh align r k f := by
  obtain ⟨σ,hσ,hh'⟩ := h.tests
  refine ⟨h.massRate,h.power,h.upper,h.flow,h.last,h.single,h.short,⟨σ,hσ,?_⟩,h.backward⟩
  intro R hR
  obtain ⟨hs,ht,hu⟩ := hh' R hR
  exact ⟨4*b.B,hA,hs.caps hL hR b.pos.1 hJ hd hist hseed h.single,ht,hu⟩

end Critical.Trajectory.Chart
