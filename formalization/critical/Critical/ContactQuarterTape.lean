import Critical.ContactBridgePath
import Critical.ContactQuarterComparison
import Critical.ContactQuarterPost
import Critical.ContactArcTape
import Critical.ContactArcSample

/-! Contact observations of a prefix with no unused future noise. -/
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


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Topology RealAxis.HeatSymbol


include h ht hp in
theorem tape_lower (u : SectionAt r) (j : ℕ) (z : Tape j) :
    let a := Readout.reference p
    let y := m.startAt p.i r B p.c p.kinetic a h.good.2.1.1 j u.k
    Screen.Lower a (Screen.form (y.A z)) (time u.s) (10*q.δ) := by
  intro a y
  let b := base p.i B p.c p.kinetic j
  let f := (m.replay r a j ⌊p.i.length⌋₊).flow r h.good.2.1.1 b
  have hc := base_clipped p.i B p.c p.kinetic j h.hl h.hb (point_mass p.size.length p.mass) z
  have hg := m.replay_geometry p.i r B p.c p.kinetic h.good.2.1.1 j
    (matrixCube_of_upper p.symm p.cube) ht rfl z
  let d := f.run b z hp hc h.good hg
  have he : d.t u.k = r.t u.k := f.time b u.k
  exact d.evolution.at_radius u.stop (he.le.trans u.before) (by rw [he]; exact u.after)

private theorem tape_gap {A : Hamiltonian} {a : RealAxis.HeatSymbol} {s δ : ℝ}
    (h : Screen.Lower a (Screen.form A) (time s) δ) (hd : β ≤ δ)
    (v : UnitTorusDomain) :
    β*‖(v:UnitTorusL2)‖^2 ≤
      time s * (⟪a.screened s A v,(v:UnitTorusL2)⟫_ℂ).re := by
  have he : Screen.corr a (time s) = a.L s := by
    rw [time,Screen.corr_radius a (Real.exp_pos _),Real.log_exp,neg_neg]
  have hl := h v
  rw [Screen.level,he,Screen.form,Screen.mass] at hl
  rw [screened_apply,inner_add_left,Complex.add_re]
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [← div_le_iff₀' (time_pos s),mul_div_right_comm]
  exact hl

def tapeContact (u : SectionAt r) (j : ℕ) : Contact (Tape j) β where
  s := u.s
  b := m.startAt p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 j u.k
  a := Readout.reference p
  principal := by
    rw [base_ref]
    exact matrixKinetic_eq_heat (matrixCube_of_upper p.symm p.cube)
  pos := q.setup.beta
  gap z := tape_gap (m.tape_lower W φ q p r h ht hp u j z) hd

theorem prepared_tape (u : SectionAt r) (j : ℕ) (z : Tape j) :
    let y := m.tapeContact W φ q p r h ht hp hd u j
    Decay.Prepared (y.b.V z) (Real.sqrt y.S) heatCost := by
  intro y
  exact tape_cost_closed p.i m r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 j
    ht h.good u.k u.stop (Real.sqrt_pos.mpr y.positive)
    (by rw [Real.sq_sqrt y.positive.le]; exact u.before) z

end Critical.Shield.Method
