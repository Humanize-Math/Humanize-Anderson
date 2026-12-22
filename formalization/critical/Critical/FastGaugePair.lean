import Critical.FastGauge
import Critical.MeterPhases

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastGaugePairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {y : State}

namespace Room
variable {s} (h : s.Room (-N,x,0)) (g : s.Room (-N,y,0))

theorem epsilon : h.data.i.ε = Real.exp (-N) := by
  refine (record_scale h.pos x).trans ?_
  simp only [neg_neg]

theorem coupling_lower : 1/Real.sqrt N ≤ h.data.g := by
  have ha := h.inside.strength.1
  change Real.pi ≤ x.2.1 * Real.sqrt (- - N) at ha
  rw [neg_neg] at ha
  rw [h.point_eq.2.1,div_le_iff₀ (Real.sqrt_pos.mpr s.pos)]
  linarith only [Real.two_le_pi,ha]

theorem source_dist (z : ℕ → Ω) :
    ‖h.source.V (restore W z) - g.source.V (restore W z)‖ ≤
      B/(Real.exp (-N))^2/(1/Real.sqrt N) * |x.2.1-y.2.1| + |x.1-y.1| := by
  have hh := VaryMatrix.initial_change W φ h.data.kinetic g.data.kinetic h.data.c g.data.c
    (s.start 0).hb.le (one_div_pos.mpr (Real.sqrt_pos.mpr s.pos))
    (i := h.data.i) (j := g.data.i) h.coupling_lower g.coupling_lower
    (h.epsilon.trans g.epsilon.symm) z
  change ‖h.source.V (restore W z) - g.source.V (restore W z)‖ ≤
    B/h.data.i.ε^2/(1/Real.sqrt N) * |h.data.g-g.data.g| + |h.data.c-g.data.c| at hh
  rwa [h.epsilon,h.point_eq.2.1,g.point_eq.2.1,h.point_eq.1,g.point_eq.1] at hh

theorem final_bound (z : ℕ → Ω) (h : s.Room (-N,x,0)) :
    ‖(s.finalPhase x).V z‖ ≤ q.setup.potential/s.startTime := by
  rw [h.finalPhase_eq]
  exact h.bounded le_rfl _

theorem principal_end (h : s.Room (-N,x,0)) :
    (s.finalPhase x).ref.D = (matrixKinetic h.data.G h.cube).D := by
  rw [h.finalPhase_eq]
  exact h.kinetic_stage _

end Room

/-- This constant need only be finite on a fixed grid. In particular it
can include the cost of the microscopic truncation. -/
theorem end_change :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x y : State}, s.Room (-N,x,0) → s.Room (-N,y,0) →
      ∀ {ε : ℝ}, 0 ≤ ε → |x.1-y.1| ≤ ε → |x.2.1-y.2.1| ≤ ε →
      (∀ k l, |G x k l - G y k l| ≤ ε) →
      ∀ z, ‖(s.finalPhase x).V z-(s.finalPhase y).V z‖ ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 s.grid.k
    (div_nonneg q.setup.bound s.startTime_pos.le)
  let A := B/(Real.exp (-N))^2/(1/Real.sqrt N)
  have hA : 0 ≤ A := by have := (s.start 0).hb; unfold A; positivity
  have ha : 1 ≤ A+1 := le_add_of_nonneg_left hA
  refine ⟨C*(A+1),one_le_mul_of_one_le_of_one_le hC ha,?_⟩
  intro x y hx hy ε hε hc hg hG z
  rw [mul_assoc,hx.finalPhase_eq,hy.finalPhase_eq]
  refine h (restore W z) hx.cube hy.cube hx.source hy.source rfl rfl (hx.stages le_rfl _)
    (hy.stages le_rfl _) (mul_nonneg (zero_le_one.trans ha) hε) ?_ ?_
  · intro i j
    rw [hx.point_eq.2.2,hy.point_eq.2.2]
    exact (hG i j).trans (le_mul_of_one_le_left hε ha)
  · rw [add_mul,one_mul]
    exact (hx.source_dist hy z).trans (add_le_add (mul_le_mul_of_nonneg_left hg hA) hc)

end Gauge
end Critical.Shield.Method.Vary

