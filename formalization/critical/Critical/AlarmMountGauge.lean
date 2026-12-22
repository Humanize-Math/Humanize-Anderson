import Critical.AlarmMountChart

/-! A retained shooting value comes from the actual scalar reading.
The corresponding gauge gives one of the meshes needed for the
subsequent off-centre comparison. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmMountGaugeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

open MeanPath

theorem observed_small {a : Course (Space Ω) m} {R z : ℝ} (hR : 0 < R)
    (hint : Interior a P R z) (hz : |z| ≤ R) : Half.Small P (2*R) a := by
  have hh (i : ℕ) (hi : i ≤ a.r.k) (u : ℝ) (hu : u ∈ a.r.arc i) :
      |heightAt a P i u| < 4*(2*R)*a.i.variance :=
    (hint.bound i hi u hu).trans (mul_lt_mul_of_pos_right (by linarith only [hR]) a.i.variance_pos)
  have hs : Stop a P (4*(2*R)*a.i.variance) a.r.k (a.r.logPoint a.r.k) :=
    ⟨le_rfl,a.r.arc_left _,fun i hi => hh i hi.le,fun t ht _ => hh _ le_rfl _ ht,
      fun h => (lt_irrefl _ h).elim⟩
  unfold Half.Small
  rw [hs.reading_eq]
  change |Cap.clip (2*R) (terminalValue a P)| ≤ 2*R
  rw [← hint.actual, Cap.clip, min_eq_right (by linarith only [(abs_le.mp hz).2,hR]),
    max_eq_right (by linarith only [(abs_le.mp hz).1,hR])]
  linarith only [hz,hR]

theorem Gauge.one (g : Gauge W φ m B N) {x : State} {R : ℝ} (h : Half.Small P R (g.sample x))
    {M : ℝ} (he : N = M) (hp : 0 < M) :
    let z := record hp x
    Half.One W φ m R (2+1) B M z.i z.c (z.i.y*Real.sqrt z.G.det / M - 1)
      (matrixCube_of_upper z.symm z.cube) := by
  subst M
  intro z
  refine ⟨(g.start x).good.2.1.1,g.mesh x,?_⟩
  rw [show z.i.y*Real.sqrt z.G.det / N - 1 =
    z.i.y*Real.sqrt z.G.det / z.i.length - 1 by rw [z.size.length]]
  exact h

end Critical.Shield.Method.Vary
