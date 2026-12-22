import Critical.PathFixedResult
import Critical.JointValue

/-! Increasing the extrapolation order in a fixed chart. At the physical
entry (0,0) the extrapolation order is absent from the Hamiltonian. For
the other entries only the eventual smallness threshold has to be renewed. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology Trajectory
open Trajectory.Chart Trajectory.FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable {α : ℝ} (d : LocalPlan α) (n : ℕ) (hn : d.s.n ≤ n)

def increase (hn : d.s.n ≤ n) : LocalPlan α where
  s := {d.s with n := n}
  upper := d.upper
  stopping := d.stopping
  damping := d.damping
  order := d.order.trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Nat.cast_le.mpr hn) 1) d.s.positive.le)
  loss := d.loss
  δ := d.δ
  gap := d.gap
  C := d.C
  large := d.large
  power := d.power

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ B L : ℝ} {q : Chart} {s : Seed.Plan d.s.β} {m : Method s.setup}

theorem increase_range (h : FixedRange φ W d L B) :
    FixedRange φ W (increase d n hn) L B := by
  refine ⟨h.positive,h.exits,h.seeds,?_,h.averages⟩
  intro s m hb
  filter_upwards [h.available s m hb,Collar.Node.small (increase d n hn).s] with j hj hs p
  have hp := hj p
  have hr := hp.range
  exact ⟨hp.basis,⟨hr.grid,hr.start,hs,hr.large,hr.power,hr.constant,hr.failures⟩,
    hp.layers,hp.aux,hp.separated⟩

theorem increase_value {j : ℕ} (p : Record.Point (scale j) L)
    (r : Seed.Mesh s.setup (scale j) (Seed.micro (L+1) B p.i))
    (h : 0 < (⌊p.i.length⌋₊:ℝ)) :
    Method.recordedValue W φ (increase d n hn) s m p r h =
    Method.recordedValue W φ d s m p r h := by
  unfold Method.recordedValue Method.rawReading Method.rawMean observation nodes
  simp only [Schedule.physical_grid, Schedule.K_formula]
  rfl

variable {d n}

theorem increase_fixed (w : q.FixedObservations φ W u ρ) (n : ℕ) (hn : w.d.s.n ≤ n) :
    ∃ p : q.FixedObservations φ W u ρ, p.d = increase w.d n hn := by
  obtain ⟨s,m,t,e⟩ := w.alarms
  refine ⟨⟨increase w.d n hn,w.power,w.continuation,w.contact,w.speed,w.B,
    increase_range w.d n hn w.ranges,⟨s,m,t,?_⟩,w.comparison,w.short⟩,rfl⟩
  obtain ⟨a,C,ha,hC,hh⟩ := e
  refine ⟨a,C,ha,hC,?_⟩
  intro i x b hi hx
  filter_upwards [hh i x b hi hx] with j hj
  filter_upwards [hj] with k hk h
  obtain ⟨r,hp,he⟩ := hk h
  refine ⟨r,hp,?_⟩
  rw [increase_value]
  exact he

end Critical.Single
