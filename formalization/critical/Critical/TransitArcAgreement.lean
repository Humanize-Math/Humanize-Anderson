import Critical.TransitArcOffNode
import Critical.TransitFlatIdentity
import Critical.FastCharged

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance offNodeMatch : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge

structure Agreement (a b : Course (Space Ω) m) : Prop where
  sync : Sync a b
  last : a.r.k = b.r.k
  times : ∀ i ≤ a.r.k, a.r.t i = b.r.t i

namespace Agreement
variable {b : Course (Space Ω) m} (h : Agreement a b)
include h

theorem point (i : ℕ) : a.r.logPoint i = b.r.logPoint i := by
  rw [Mesh.logPoint,Mesh.logPoint,h.times _ (min_le_right _ _),h.last]

theorem arc (i : ℕ) : a.r.arc i = b.r.arc i := by
  rw [Mesh.arc,Mesh.arc,h.point,h.point]

theorem phase (hi : i ≤ a.r.k) : a.pre i = b.pre i :=
  h.sync.phase i (fun _ hj => h.times _ (hj.trans hi))

theorem height (hi : i ≤ a.r.k) (t : ℝ) :
    heightAt a P i t = heightAt b P i t := by
  unfold heightAt courseField
  rw [h.sync.symbol,h.phase hi]

theorem stopped_zero (hi : MeanPath.Interior a P R 0)
    (hr : 0 < R) (ha : 5*R ≤ A) : reading b P R A = 0 := by
  have he (l : ℕ) (hl : l ≤ b.r.k) (t : ℝ) (ht : t ∈ b.r.arc l) :
      |heightAt b P l t| < A*b.i.variance := by
    rw [← h.last] at hl
    rw [← h.arc] at ht
    rw [← h.height hl,← h.sync.input]
    exact (hi.bound l hl t ht).trans_le (mul_le_mul_of_nonneg_right ha a.i.variance_pos.le)
  have hs : Stop b P (A*b.i.variance) b.r.k (b.r.logPoint b.r.k) :=
    ⟨le_rfl,b.r.arc_left _,fun i hi => he i hi.le,fun t ht _ => he _ le_rfl t ht,
      fun hh => (lt_irrefl _ hh).elim⟩
  have hz : heightAt b P b.r.k (b.r.logPoint b.r.k) / b.i.variance = 0 := by
    rw [← h.last,← h.point,← h.height le_rfl,← h.sync.input]
    exact hi.actual.symm
  rw [hs.reading_eq,hz,Cap.clip,min_eq_right (by linarith),max_eq_right (by linarith)]

end Agreement

variable (g g' : Gauge W φ m B N)

theorem agree_grid (he : OffNode β q.setup.g B N) :
    g.grid.k = g'.grid.k ∧ ∀ i ≤ g.grid.k, g.grid.t i = g'.grid.t i := by
  apply g.grid.same_length g'.grid
  rw [micro,record_length]
  exact he

theorem agree_course (he : OffNode β q.setup.g B N) (x : State) :
    Agreement (g.sample x) (g'.sample x) := by
  have h := g.rolling_sync g' x le_rfl rfl
  rw [g.rolling_at_base] at h
  obtain ⟨hk,ht⟩ := g.agree_grid g' he
  obtain ⟨ha,hb⟩ := g.mesh_indices x
  obtain ⟨hc,hd⟩ := g'.mesh_indices x
  refine ⟨h,ha.symm.trans (hk.trans hc),?_⟩
  intro i hi
  exact (congrFun hb.symm i).trans ((ht i (hi.trans_eq ha.symm)).trans (congrFun hd i))

theorem agree_readings (he : OffNode β q.setup.g B N) (M : ℝ) :
    g.readings M = g'.readings M := by
  funext x a
  obtain ⟨hk,_⟩ := g.agree_grid g' he
  have hpre := (g.agree_course g' he x).phase (g.mesh_indices x).1.le
  unfold readings acquisition finalPhase
  rw [g.grid.stop,g'.grid.stop,hpre,hk]

end Gauge
end Critical.Shield.Method.Vary
