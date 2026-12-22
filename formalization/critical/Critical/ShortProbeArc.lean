import Critical.ShortProbeBundle
import Critical.ShortRunTimes
import Critical.JointPointKernel

/-! The observation at a short scale is the pre-insertion field on
the actual course at log radius, including the factor w². -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)
  (h : Available W φ d q m p B) (hv : RecordValid d q p)
  (ha : RecordBound W φ d q m p B)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
  (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β)


open Alarm ShortAt Alarm.Mass Trajectory.FirstContact Topology


def shortCourse : Course (Space Ω) m :=
  Alarm.physical W φ m (L+1) B (scale j) p.i p.c (recordDefect p)
    (matrixCube_of_upper p.symm p.cube) h.layers.1.good.2.1.1 r

local notation "a₀" => shortCourse W φ d q m p h r

theorem short_admissible {J : ℝ} (hd : d.s.β ≤ 10*q.δ)
    (hx : |p.c-1| < J*p.g^2/p.i.ε^2)
    (hg : matrixCube p.G (1/Real.sqrt p.i.length)) (hv : RecordValid d q p) :
    AdmissibleRecord W φ q m L B J (a₀) := by
  refine ⟨scale j,p,r,h.layers.1,h.range.grid.fits,principal_of_valid d q p hv,hd,hx,?_,hg,?_⟩
  · rw [p.size.length]; exact hv.2
  rw [show p.i.y*Real.sqrt p.G.det/p.i.length - 1 = recordDefect p by rw [p.size.length]; rfl]
  rfl

theorem short_log {w : ℝ} (hw : 0 < w) {k : ℕ} (hk : r.Holds w k) :
    Real.log w ∈ r.arc k := by
  unfold Mesh.arc Mesh.logPoint
  rw [min_eq_left hk.1.le,min_eq_left hk.1]
  exact ⟨Real.log_le_log (Real.sqrt_pos.mpr (r.pos _))
    (Real.sqrt_le_iff.mpr ⟨hw.le,hk.2.1⟩),
    Real.log_le_log hw ((Real.le_sqrt hw.le (r.pos _).le).mpr hk.2.2.le)⟩

private theorem scale_field {W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {N D ξ a w : ℝ} {b : Record.Band φ W' N D ξ a}
    (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) (ω : Ω × ℝ) :
    (y.random hw h₁ z).V ω = ((w^2:ℝ):ℂ) •
      arcPotential (reference b.p) (b.atLayer y.m) (Real.log w) ω := by
  have hd : IsDomainInverse (reference b.p).D (b.atLayer y.m).ref.G := by
    rw [← y.base ω y.m y.stop]
    exact (b.atLayer y.m).ref.inv
  have hf := (Alarm.Mass.frozen (U := y.U ω)
    (Alarm.Mass.inverse (reference b.p) hd (t := radiusTime (Real.log w))) (y.inverse ω)
    (by
      intro u
      rw [y.apply]
      change _ = (reference b.p).D u +
        Screen.corr (reference b.p) (radiusTime (Real.log w)) (u:UnitTorusL2) +
        y.U ω (u:UnitTorusL2)
      rw [radiusTime,Real.exp_log hw,Screen.corr_radius _ hw])).2
  exact congrArg (fun U : UnitTorusOperator => ((w^2:ℝ):ℂ) • U) hf.symm

theorem short_field {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) {k : ℕ} (hk : r.Holds w k)
    (z : Record.Box) (ω : Space Ω) :
    ((m.shortObservation W φ d q p h hv ha r hp hw hk).random hw h₁ z).V ω =
      ((w^2:ℝ):ℂ) • courseField (a₀) k (Real.log w) ω :=
  scale_field φ (m.shortObservation W φ d q p h hv ha r hp hw hk) hw h₁ z ω

end Critical.Shield.Method
