import PaperAlignment.SingleWindow

/-! The terminal variance bound is independent of the order of the
extrapolation at the physical origin. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology Trajectory
open Trajectory.Chart Trajectory.FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable {α : ℝ} (d : LocalPlan α) (n : ℕ) (hn : d.s.n ≤ n)


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ B L : ℝ} {q : Chart} {s : Seed.Plan d.s.β} {m : Method s.setup}


theorem increase_entry {Z : Type} (j : ℕ) (A : Z → Hamiltonian) :
    terminalEntry (increase d n hn).s j A = terminalEntry d.s j A := by
  unfold terminalEntry observation nodes
  simp only [Schedule.physical_grid, Schedule.K_formula]
  rfl

variable {d n}

theorem increase_controlled (w : q.FixedObservations φ W u ρ) (n : ℕ) (hn : w.d.s.n ≤ n)
    (hw : w.Controlled) :
    ∃ p : q.FixedObservations φ W u ρ, p.d = increase w.d n hn ∧ p.Controlled := by
  have hB : ∃ p : q.FixedObservations φ W u ρ, p.d = increase w.d n hn ∧ p.B = w.B := by
    obtain ⟨s,m,t,e⟩ := w.alarms
    refine ⟨⟨increase w.d n hn,w.power,w.continuation,w.contact,w.speed,w.B,
      increase_range w.d n hn w.ranges,⟨s,m,t,?_⟩,w.comparison,w.short⟩,rfl,rfl⟩
    obtain ⟨a,C,ha,hC,hh⟩ := e
    refine ⟨a,C,ha,hC,?_⟩
    intro i x b hi hx
    filter_upwards [hh i x b hi hx] with j hj
    filter_upwards [hj] with k hk h
    obtain ⟨r,hp,he⟩ := hk h
    refine ⟨r,hp,?_⟩
    rw [increase_value]
    exact he
  
  obtain ⟨p,hp,hB⟩ := hB
  refine ⟨p,hp,?_⟩
  rw [FixedObservations.Controlled,hp,hB]
  obtain ⟨s,m,t,hh,hstrong⟩ := hw
  refine ⟨s,m,t,?_,hstrong⟩
  intro i a x hi hx
  obtain ⟨C,hC,h⟩ := hh i a x hi hx
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with j hj
  filter_upwards [hj] with k hk hv
  obtain ⟨r,h₀,he⟩ := hk hv
  refine ⟨r,h₀,?_⟩
  rw [increase_entry]
  exact he

end Critical.Single
