import Critical.TransitTurns
import Critical.AlarmBridgePass

noncomputable section
namespace Critical.Shield.Alarm.Course
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitCourseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {s : Seed.Plan β} {m : Method s.setup}
  (b : Course (Space Ω) m) (P : ProbabilityMeasure Ω)

def finalTime := b.r.t b.r.k

def greenScale := cutoffGreenSymbol b.finalTime 1

/-- At the last measurement the cap in the operator is isotropic. -/
def plainVector (z : Space Ω) : UnitTorusL2 :=
  resolved ((b.pre b.r.k).A z + (freeCorrection 1 b.finalTime zero_lt_one
    (b.r.pos b.r.k)).toLinearMap.comp UnitTorusDomain.subtype) zeroMode

/-- The factor compensating the mass coordinate is evaluated with the kinetic symbol. -/
def frozenVector (z : Space Ω) : UnitTorusL2 :=
  resolved ((b.pre b.r.k).A z +
    (Screen.corr b.a b.finalTime).toLinearMap.comp UnitTorusDomain.subtype) zeroMode

def massFactor := b.greenScale⁻¹^2 * (∫ z, ‖b.frozenVector z‖^2 ∂supply P)

def quarter := (b.i.length/(β*b.N))^(1/4:ℝ)

def fourthTail (S a : ℝ) :=
  (supply P).real {z | (b.greenScale^2*S^a)^2/2 < fourth (b.plainVector z)} ≤
    Real.exp (-80*b.N)

structure Measurements (ρ S a : ℝ) (f : ℕ) : Prop where
  localTest : Vary.Gauge.passes b P f
  finalTest : b.fourthTail P S a
  tangent : |b.massFactor P - b.quarter| ≤ S^(-ρ)/16

end Critical.Shield.Alarm.Course

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitCourseLineInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (l : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))

def trialCourse (c : ℝ) :=
  Alarm.physical W φ m (q.L+1) B (scale l) p.i c
    (p.i.y*Real.sqrt p.G.det/N-1) (matrixCube_of_upper p.symm p.cube)
    hn (mesh l p.i hr)

theorem trial_time (c : ℝ) :
    (q.trialCourse φ W d B s m mesh p l hr hn c).finalTime = (d.s.d l)^2 :=
  (mesh l p.i hr).read_time d.s l

theorem trial_scale (c : ℝ) :
    (q.trialCourse φ W d B s m mesh p l hr hn c).greenScale = (d.s.data l).K := by
  rw [Alarm.Course.greenScale,q.trial_time]
  rfl

theorem trial_plain {c : ℝ} (hc : |c-1| ≤ (q.L+1)/p.i.ε^2) (z : Space Ω) :
    resolved (q.lineOperator φ W d B s m mesh p l hr hn c z) zeroMode =
      (q.trialCourse φ W d B s m mesh p l hr hn c).plainVector z := by
  unfold lineOperator lineSample Schedule.physicalOrigin
  rw [q.massExtension_eq hc]
  let b := q.trialCourse φ W d B s m mesh p l hr hn c
  have he : freeCorrection 1 b.finalTime zero_lt_one (b.r.pos b.r.k) =
      freeCorrection 1 ((d.s.d l)^2) zero_lt_one (sq_pos_of_pos (d.s.hd l)) := by
    congr 1
    exact q.trial_time φ W d B s m mesh p l hr hn c
  unfold Alarm.Course.plainVector
  rw [he]
  rfl

theorem trial_anchor {c : ℝ} (hc : |c-1| ≤ (q.L+1)/p.i.ε^2) :
    q.anchor φ W d B s m mesh p l hr hn c =
      (q.trialCourse φ W d B s m mesh p l hr hn c).massFactor P := by
  unfold anchor lineSample Schedule.frozen Alarm.Course.massFactor Alarm.Course.frozenVector
  rw [q.trial_scale,q.massExtension_eq hc]
  simp only [q.trial_time]
  rfl

theorem trial_flags (c : ℝ) (f : ℕ) :
    Vary.Gauge.passes (q.trialCourse φ W d B s m mesh p l hr hn c) P f →
      ∀ j < (mesh l p.i hr).k, ∀ u,
        (supply P).real (m.localFault W φ p.i (mesh l p.i hr) hn
          (matrixCube_of_upper p.symm p.cube) c f j u) ≤
          Real.exp (-(|m.badRate|+12)*p.i.length) := id

end Critical.Trajectory.Chart
