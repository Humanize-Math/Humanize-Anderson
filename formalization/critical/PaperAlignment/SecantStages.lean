import PaperAlignment.SecantSource
import Critical.FastPhysicalTable
import PaperAlignment.SecantPhysical

/-! On the full product with a resampled constant mode, with no change of law. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantStagesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem source_space_dist (z : Space Ω) :
    ‖h.source.V z - g.source.V z‖ ≤
      B/(Real.exp (-N))^2/(1/Real.sqrt N) * |x.2.1-y.2.1| + |x.1-y.1| := by
  have hh := VaryMatrix.Chord.initial_change W φ h.data.kinetic g.data.kinetic h.data.c g.data.c
    (s.start 0).hb.le (one_div_pos.mpr (Real.sqrt_pos.mpr s.pos))
    (i := h.data.i) (j := g.data.i) h.coupling_lower g.coupling_lower
    (h.epsilon.trans g.epsilon.symm) z
  change ‖h.source.V z - g.source.V z‖ ≤
    B/h.data.i.ε^2/(1/Real.sqrt N) * |h.data.g-g.data.g| + |h.data.c-g.data.c| at hh
  rwa [h.epsilon,h.point_eq.2.1,g.point_eq.2.1,h.point_eq.1,g.point_eq.1] at hh

end Room

def chartStage (s : Gauge W φ m B N) (l : ℕ) (x : State) : Sample (Space Ω) :=
  (s.rolling N x).pre l

namespace Room
variable {s} (h : s.Room (-N,x,0))

theorem chartStage_eq (l : ℕ) : chartStage s l x = h.stage l := by
  unfold chartStage stage
  rw [← s.fixed_rolling le_rfl]
  have he {M : ℝ} (hm : 0 < M) (he : M = N) :
      s.fixedCourse hm x = s.fixedCourse s.pos x := by subst M; rfl
  rw [he h.pos (neg_neg N)]

end Room
variable {l : ℕ}

theorem chartStage_change (hl : l ≤ s.grid.k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x y : State}, s.Room (-N,x,0) → s.Room (-N,y,0) →
      ∀ {ε : ℝ}, 0 ≤ ε → |x.1-y.1| ≤ ε → |x.2.1-y.2.1| ≤ ε →
      (∀ k l, |G x k l - G y k l| ≤ ε) →
      ∀ z, ‖(s.chartStage l x).V z-(s.chartStage l y).V z‖ ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 l
    (div_nonneg q.setup.bound s.startTime_pos.le)
  let A := B/(Real.exp (-N))^2/(1/Real.sqrt N)
  have hA : 0 ≤ A := by have := (s.start 0).hb; unfold A; positivity
  have ha : 1 ≤ A+1 := le_add_of_nonneg_left hA
  refine ⟨C*(A+1),one_le_mul_of_one_le_of_one_le hC ha,?_⟩
  intro x y hx hy ε hε hc hg hG z
  rw [mul_assoc,hx.chartStage_eq,hy.chartStage_eq]
  refine h z hx.cube hy.cube hx.source hy.source rfl rfl (hx.stages hl _)
    (hy.stages hl _) (mul_nonneg (zero_le_one.trans ha) hε) ?_ ?_
  · intro i j
    rw [hx.point_eq.2.2,hy.point_eq.2.2]
    exact (hG i j).trans (le_mul_of_one_le_left hε ha)
  · rw [add_mul,one_mul]
    exact (hx.source_space_dist hy z).trans (add_le_add (mul_le_mul_of_nonneg_left hg hA) hc)

theorem chart_gap {a : Coordinates.Kinetic} {t : ℝ} (hl : l ≤ s.grid.k)
    (ht : s.grid.t l ≤ t) (ht' : t ≤ (1+10*q.setup.δ/2)*s.grid.t l)
    (h : s.Room (-N,x,0)) (hx : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024) :
    LinearFlow.Meter.Safe (chartStage s l x) t a (t/(β/2)) := by
  have hn : matrixCube h.data.G (β/1024) := by rw [h.point_eq.2.2]; exact cube x hx
  have hb : β ≤ 1 := by linarith only [q.short]
  rw [h.chartStage_eq]
  exact LinearFlow.Meter.safe_of_lower ((s.grid.pos _).trans_le ht) q.beta hb s.step h.cube
    hn ha (fun z => h.lower hl z t ht ht')

end Gauge
end Critical.Shield.Method.Vary
