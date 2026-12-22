import Critical.PathShooting

/-! The remaining path tests can use the generated shot. In particular
the terminal mass, all observations and all shifted paths share the
same underlying sequence of experiments. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure PathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)
    (r : Contact.Rates) (k : ℕ) {b : MassBox φ} (f : ∀ i, Option (Launch W i b)) : Prop where
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  flow : q.Continues φ W u s m B J (r.height φ d.s.β J) k f
  last : q.LastRecord d u
  single : q.SinglePath u
  short : q.SpatialTests φ W u d B s m mesh
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ (scope : Alarm.Course (Space Ω) m → Prop) (M : ℝ), 1 ≤ M ∧ 8*(10*s.setup.δ)*M < 1/100 ∧
      q.Sampled φ W u s m B R scope ∧ Alarm.OffBall.Tests W φ m (q.L+1) B scope M (|m.badRate|+12) ∧
      q.OffSteps φ W d B s m mesh align u scope R ∧
      q.OffPairs φ W d B s m mesh align u scope R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m mesh align) B C r

variable {φ W u q d s m mesh align} {k : ℕ} {b : MassBox φ} {f : ∀ i, Option (Launch W i b)}
  {J : ℝ}

theorem PathTests.off (h : q.PathTests φ W u d B J s m mesh align r k f)
    (hL : 0 < q.L) (hr : 0 < q.rate) (hs : 20*q.rate ≤ 1) (hh : 103 < m.H)
    (ha : m.ReadyBasis φ (q.L+1) B) (hc : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hf : MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f)
    (hA : 6*b.B ≤ r.height φ d.s.β J) (hb : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k)
    (hv : Method.Vary.Control W φ m 2 B J b.B (r.height φ d.s.β J) k) :
    q.OffTests φ W d B s m mesh align u := by
  refine ⟨hL,hr,hs,h.massRate,h.power,h.upper,⟨b,?_⟩,h.last,ha,hh,hc,h.single,h.short,h.tests⟩
  exact (h.flow.shooting hf hA hb ht hv).mono fun _ h _ => h

theorem clip_bound {H : ℝ} (hc : Alarm.OffBall.Clipping W φ H B) (hh : |m.badRate|+12 ≤ H) :
    Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
  obtain ⟨T,ht⟩ := hc
  refine ⟨T,?_⟩
  intro i hi hg
  exact (ht i hi hg).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [hh]) i.length_pos.le))

end Critical.Trajectory.Chart
