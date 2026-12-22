import Critical.RadialCompareScalm
import Critical.StripGauge
import Critical.StripThrough

/-! The physical observable on a gauge at an arbitrary point
of a face. Its arguments are the same as those of the height. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ} {R c : ℝ} {x : Trajectory.Body} {j : ℕ} {t : ℝ}
open MeanPath
local notation "State" => Trajectory.Body


open Classical in
def read (s : Gauge W φ m B N) (x : State) (j : ℕ) (t : ℝ) : ℝ :=
  if h : Face (s.sample x) t j ∧ Principal (record s.pos x).kinetic then
    let u := (s.mesh x).onArc h.1.bound h.1.inside
    let y := m.physicalContact W φ q (record s.pos x) (s.mesh x) (s.start x) u
      (s.fits_at x) h.2 s.step
    y.physicalMean (Seed.product P : Measure (ℕ → Ω))
  else 0

theorem read_eq (s : Gauge W φ m B N) (hi : Face (s.sample x) t j)
    (hp : Principal (record s.pos x).kinetic) :
    let u := (s.mesh x).onArc hi.bound hi.inside
    let y := m.physicalContact W φ q (record s.pos x) (s.mesh x) (s.start x) u
      (s.fits_at x) hp s.step
    s.read x j t = y.physicalMean (Seed.product P : Measure (ℕ → Ω)) := by
  rw [read,dif_pos (And.intro hi hp)]

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem scalm (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup)
    (hm : MovingProbes m) (rates : Contact.Rates) (hR : 0 < R) :
    ∀ᶠ N in atTop, ∀ {B J : ℝ} (s : Gauge W φ m B N) {x : State}, Trajectory.Body.Safe β J N x →
      ∀ {j : ℕ} {t : ℝ}, Face (s.sample x) t j →
      LowOrders (s.sample x) P j t (coupling (s.sample x).i.strength (s.sample x).i.ε) rates →
      |heightAt (s.sample x) P j t - Real.exp t^2*s.read x j t| ≤
        R/60*(s.sample x).i.variance := by
  filter_upwards [m.scalm W φ q hm rates hR] with N hn
  intro B J s x hx j t hi ho
  let p := record s.pos x
  let u := (s.mesh x).onArc hi.bound hi.inside
  have hp  := Trajectory.Body.principal s.pos x hx s.large
  have hG : matrixCube p.G (1/Real.sqrt N) := by
    rw [show p.G = G x from (values s.pos x hx.toInside).2.2]
    exact Trajectory.Body.cube x hx.small
  have hh := hn le_rfl p (s.mesh x) (s.start x) u (s.fits_at x) hp s.step
    (s.start x).good (p.i.y*Real.sqrt p.G.det/p.i.length - 1) hG
  change LowOrders (s.sample x) P j (- -t) p.g rates →
    |heightAt (s.sample x) P j (- -t) -
      Real.exp (- -t)^2*(m.physicalContact W φ q p (s.mesh x) (s.start x) u
        (s.fits_at x) hp s.step).physicalMean (Seed.product P : Measure (ℕ → Ω))| ≤
      R/60*(s.sample x).i.variance at hh
  rw [neg_neg] at hh
  rw [s.read_eq hi hp]
  exact hh ho

end Critical.Shield.Method.Vary.Gauge
