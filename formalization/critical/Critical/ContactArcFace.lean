import Critical.ContactArcCharge
import Critical.ContactArcSample

/-! Identification of the screened potential on each side of an
insertion. This computation takes place before taking expectations. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


open Alarm.Mass

theorem frozen_arc {a : RealAxis.HeatSymbol} {d : Kinetic} {σ δ : ℝ} (hd : d.D = a.D)
    (b : Modes.Sample Ω) {x : ℝ} (hx : radiusTime x = σ) (z : Ω)
    (e : Medium a d σ δ) (he : e.U = b.V z) :
    arcPotential a b x z = e.effective := by
  have hk : IsDomainInverse a.D d.G := hd ▸ d.inv
  rw [arcPotential,hx,← he]
  exact (Alarm.Mass.frozen (Alarm.Mass.inverse a hk (t := σ)) e.step.eqn
    (by intro u
        change d.D u + e.U u + Screen.corr a σ u = a.D u + Screen.corr a σ u + e.U u
        rw [hd,add_right_comm])).2

variable {j : ℕ} {κ : ℝ}
    (b : EdgeChange p.i m r B p.c h.good.2.1.1 j
      (matrixCube_of_upper p.symm p.cube) κ)

theorem jump_entry (z : ℕ → Ω) :
    let x := r.logPoint (j+1)
    let e := fun k => arcEntry (Readout.reference p) (m.reached W φ q p r h k).start x z
    (e (j+1) - e j).re = b.payment (m.data W φ p.i r j (restore W z)) := by
  let d := p.kinetic
  let a := Readout.reference p
  let hn := h.good.2.1.1
  let y := original W φ p.i B p.c d
  let u := m.data W φ p.i r j (restore W z)
  have he : (b.post u).U = (m.reached W φ q p r h (j+1)).start.V z := by
    rw [b.after]
    exact m.same_potential W φ p.i r B p.c d a hn j (restore W z) j le_rfl (fun _ => true)
  have hf : (b.pre u).U = (m.reached W φ q p r h j).start.V z := by
    rw [b.before]
    suffices hh : ∀ l ≤ j, (m.startAt p.i r B p.c d a hn j l).V u =
        (m.prior W r a hn y l).V (restore W z) from hh j le_rfl
    rintro (_|l) hl
    · rfl
    · exact m.same_potential W φ p.i r B p.c d a hn j (restore W z) l
        (Nat.le_of_succ_le hl) (fun _ => true)
  have hx : radiusTime (r.logPoint (j+1)) = (crossRadius r j)^2 := by
    rw [radiusTime,Mesh.logPoint,min_eq_left b.valid,Real.exp_log (Real.sqrt_pos.mpr (r.pos _))]
  have hd : d.D = a.D := matrixKinetic_eq_heat (matrixCube_of_upper p.symm p.cube)
  dsimp only [arcEntry]
  rw [frozen_arc hd _ hx z _ he,frozen_arc hd _ hx z _ hf]
  exact congrArg Complex.re ((b.post u).difference (b.pre u) (Stay.wave 0) unitVector)

end Critical.Shield.Method
