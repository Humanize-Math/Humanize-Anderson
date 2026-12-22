import Critical.FastGaugePair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastBeadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {a : Coordinates.Kinetic} {l : ℕ}

def gridPhase (l : ℕ) (x : State) : Sample (ℕ → Ω) :=
  restrictSample (restore_measurable W) ((s.sample x).pre l)


variable {s} in
theorem Room.gridPhase_eq (h : s.Room (-N,x,0)) (l : ℕ) :
    s.gridPhase l x = restrictSample (restore_measurable W) (h.stage l) := by
  have h₁ : (s.fixedCourse s.pos x).pre l = (s.sample x).pre l := by
    rw [s.fixed_rolling le_rfl]
    exact (s.rolling_sync s x le_rfl rfl).phase _ (fun l _ =>
      congrFun (s.mesh_eq x).2.symm l)
  have he {M : ℝ} (hm : 0 < M) (he : M = N) :
      s.fixedCourse hm x = s.fixedCourse s.pos x := by subst M; rfl
  change s.gridPhase l x = restrictSample _ ((s.fixedCourse h.pos x).pre l)
  rw [he h.pos (neg_neg N),h₁]
  rfl

theorem gap_gridPhase (hl : l ≤ s.grid.k) (hx : Inside N x) (h : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024) :
    LinearFlow.Meter.Safe (s.gridPhase l x) (s.grid.t l) a ((s.grid.t l)/(β/2)) := by
  let r := s.room_end hx h
  have hn : matrixCube r.data.G (β/1024) := by rw [r.point_eq.2.2]; exact cube x h
  have hb : β ≤ 1 := by linarith only [q.short]
  rw [r.gridPhase_eq]
  refine LinearFlow.Meter.safe_of_lower (s.grid.pos _) q.beta hb s.step r.cube hn ha ?_
  intro z
  exact r.lower hl (restore W z) _ le_rfl
    (le_mul_of_one_le_left (s.grid.pos _).le (by linarith only [q.setup.pos]))

namespace Room
variable {s}
theorem gridPhase_bound (hl : l ≤ s.grid.k) (z : ℕ → Ω) (h : s.Room (-N,x,0)) :
    ‖(s.gridPhase l x).V z‖ ≤ q.setup.potential/s.startTime := by
  rw [h.gridPhase_eq]
  exact h.bounded hl _

theorem principal_gridPhase (l : ℕ) (h : s.Room (-N,x,0)) :
    (s.gridPhase l x).ref.D = (matrixKinetic h.data.G h.cube).D := by
  rw [h.gridPhase_eq]
  exact h.kinetic_stage _

end Room

/-- This constant need only be finite on a fixed grid. In particular it
can include the cost of the microscopic truncation. -/
theorem gridPhase_change (hl : l ≤ s.grid.k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x y : State}, s.Room (-N,x,0) → s.Room (-N,y,0) →
      ∀ {ε : ℝ}, 0 ≤ ε → |x.1-y.1| ≤ ε → |x.2.1-y.2.1| ≤ ε →
      (∀ k l, |G x k l - G y k l| ≤ ε) →
      ∀ z, ‖(s.gridPhase l x).V z-(s.gridPhase l y).V z‖ ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 l
    (div_nonneg q.setup.bound s.startTime_pos.le)
  let A := B/(Real.exp (-N))^2/(1/Real.sqrt N)
  have hA : 0 ≤ A := by have := (s.start 0).hb; unfold A; positivity
  have ha : 1 ≤ A+1 := le_add_of_nonneg_left hA
  refine ⟨C*(A+1),one_le_mul_of_one_le_of_one_le hC ha,?_⟩
  intro x y hx hy ε hε hc hg hG z
  rw [mul_assoc,hx.gridPhase_eq,hy.gridPhase_eq]
  refine h (restore W z) hx.cube hy.cube hx.source hy.source rfl rfl (hx.stages hl _)
    (hy.stages hl _) (mul_nonneg (zero_le_one.trans ha) hε) ?_ ?_
  · intro i j
    rw [hx.point_eq.2.2,hy.point_eq.2.2]
    exact (hG i j).trans (le_mul_of_one_le_left hε ha)
  · rw [add_mul,one_mul]
    exact (hx.source_dist hy z).trans (add_le_add (mul_le_mul_of_nonneg_left hg hA) hc)

end Gauge
end Critical.Shield.Method.Vary

