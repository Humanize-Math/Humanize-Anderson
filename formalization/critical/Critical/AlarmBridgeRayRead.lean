import Critical.AlarmBridgeRay

/-! The terminal reading of a mass ray agrees on the whole
unclipped range with the normalized scalar response. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeRayReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 160000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath

namespace MassRay
variable (b : MassRay W φ m B N)

def courseAt (c : ℝ) := course W φ q m b.p b.r b.start c

def price (β N : ℝ) := RealAxis.HeatSymbol.time (β*N)
def factor (β N : ℝ) := cutoffGreenSymbol (price β N) 1

def observation (norms : Collar.normalized m) :=
  (b.slice norms).response.mean (Seed.product P : Measure (ℕ → Ω)) (factor β N)

private theorem read_compress (norms : Collar.normalized m) (c : ℝ) :
    terminalValue (b.courseAt (compress N c)) P =
      price β N / b.p.i.variance * b.observation norms c := by
  let t := b.r.logPoint b.r.k
  have hh : heightAt (b.courseAt (compress N c)) P b.r.k t =
      arcMean (b.reached c).a (b.reached c).b (Seed.product P) (-(b.reached c).s) := by
    have hu : -(b.reached c).s = t := neg_neg t
    rw [hu]
    exact height W φ q m b.p b.r b.start b.fit b.principal b.step le_rfl (compress N c)
      (limit N c) (b.r.arc_left b.r.k)
  have he : arcMean (b.reached c).a (b.reached c).b (Seed.product P) (-(b.reached c).s) =
      price β N * b.observation norms c := (b.slice norms).scalar (Seed.product P) c
  change heightAt (b.courseAt (compress N c)) P b.r.k t / b.p.i.variance = _
  rw [hh,he,div_mul_eq_mul_div]

theorem read (norms : Collar.normalized m) {c : ℝ} (hc : |c| ≤ 2*Real.exp (2*N)) :
    terminalValue (b.courseAt c) P = price β N / b.p.i.variance * b.observation norms c := by
  have he := b.read_compress norms c
  have hh : compress N c = c := Secant.Mass.clamp_id (abs_le.mp hc)
  rwa [hh] at he

end MassRay

namespace Gauge
variable (s : Gauge W φ m B N) {x : State}

def massRay (hx : Trajectory.Body.Safe β J N x) : MassRay W φ m B N :=
  ⟨record s.pos x,s.mesh x,⟨s.start x,s.fits_at x,principal s.pos x hx s.large,s.step⟩⟩

private def fieldAt (p : Record.Point N 2)
    (h : Start φ (Seed.copy W 0) q.setup (2+1) B N p.i) :=
  let r : Mesh q.setup N (micro (2+1) B p.i) :=
    {s.grid with start := by rw [s.grid.start,micro,micro,record_length,p.size.length]}
  course W φ q m p r h p.c

private theorem field_eq {p p' : Record.Point N 2}
    (h : Start φ (Seed.copy W 0) q.setup (2+1) B N p.i)
    (h' : Start φ (Seed.copy W 0) q.setup (2+1) B N p'.i)
    (he : p = p') : s.fieldAt p h = s.fieldAt p' h' := by
  subst p'
  rfl

theorem on_ray (hx : Trajectory.Body.Safe β J N x) {c : ℝ} (hc : |c| ≤ 2*Real.exp (2*N)) :
    s.sample (c,x.2) = (s.massRay hx).courseAt c := by
  have hy : Inside N (c,x.2) := ⟨hx.strength,hc,hx.matrix⟩
  have he : record s.pos (c,x.2) = atMass (record s.pos x) c hc := by
    rw [exact_record _ _ hy,exact_record _ _ hx.toInside]
    rfl
  exact s.field_eq (p' := atMass (record s.pos x) c hc) (s.start _) (s.start x) he

theorem ray_read (norms : Collar.normalized m) (hx : Trajectory.Body.Safe β J N x)
    {c : ℝ} (hc : |c| ≤ 2*Real.exp (2*N)) :
    terminalValue (s.sample (c,x.2)) P =
      MassRay.price β N / (s.massRay hx).p.i.variance * (s.massRay hx).observation norms c := by
  rw [s.on_ray hx hc]
  exact (s.massRay hx).read norms hc

end Gauge
end Critical.Shield.Method.Vary

