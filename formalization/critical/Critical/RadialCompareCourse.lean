import Critical.ContactVolumeBounds

/-! The survey cutoff may be shorter than the nominal mesh length.
A geometric gap uses the new count budget and the original cutoff
for the initial clipping and the Fourier grid. -/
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
  {β N M K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup M (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open RealAxis.HeatSymbol

open Alarm

variable (ht : Fits q.setup M ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ) (hg : q.setup.Good M ⌊p.i.length⌋₊)


def movingStage (k : ℕ) :=
  m.restored W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 k

private theorem compare_gap {A : Hamiltonian} {a : RealAxis.HeatSymbol} {s δ : ℝ}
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


def fixedContact (u : SectionAt r)
    (ht : Fits q.setup M ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (hg : q.setup.Good M ⌊p.i.length⌋₊) : Contact (ℕ → Ω) β where
  s := u.s
  b := (m.movingStage W φ q p r h u.k).start
  a := Readout.reference p
  principal := by
    let l := m.rule W r (Readout.reference p) ⌊p.i.length⌋₊
    let b := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
    exact (congrArg Modes.Kinetic.D (l.principal r h.good.2.1.1 b u.k)).trans
      (matrixKinetic_eq_heat (matrixCube_of_upper p.symm p.cube))
  pos := q.setup.beta
  gap z := by
    apply compare_gap _ hd
    exact m.gap W r (matrixCube_of_upper p.symm p.cube) h.good.2.1.1
      (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic) ht hg rfl hp
      (seed_commutes φ (Seed.copy W 0) B p.i p.c p.kinetic) (restore W z)
      (h.clipped (point_mass p.size.length p.mass) p.kinetic _)
      u.k u.stop (time u.s) u.before u.after

include h ht hp hg in
theorem fixed_tape_lower (u : SectionAt r) (j : ℕ) (z : Tape j) :
    let a := Readout.reference p
    let y := m.startAt p.i r B p.c p.kinetic a h.good.2.1.1 j u.k
    Screen.Lower a (Screen.form (y.A z)) (time u.s) (10*q.δ) := by
  intro a y
  let b := base p.i B p.c p.kinetic j
  let f := (m.replay r a j ⌊p.i.length⌋₊).flow r h.good.2.1.1 b
  have hc := base_clipped p.i B p.c p.kinetic j h.hl h.hb (point_mass p.size.length p.mass) z
  have hgeo := m.replay_geometry p.i r B p.c p.kinetic h.good.2.1.1 j
    (matrixCube_of_upper p.symm p.cube) ht rfl z
  let d := f.run b z hp hc hg hgeo
  have he : d.t u.k = r.t u.k := f.time b u.k
  exact d.evolution.at_radius u.stop (he.le.trans u.before) (by rw [he]; exact u.after)


def fixedTape (u : SectionAt r)
    (ht : Fits q.setup M ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (hg : q.setup.Good M ⌊p.i.length⌋₊) (j : ℕ) : Contact (Tape j) β where
  s := u.s
  b := m.startAt p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 j u.k
  a := Readout.reference p
  principal := by
    rw [base_ref]
    exact matrixKinetic_eq_heat (matrixCube_of_upper p.symm p.cube)
  pos := q.setup.beta
  gap z := compare_gap (m.fixed_tape_lower W φ q p r h ht hp hg u j z) hd


theorem fixed_control (u : SectionAt r) :
    Contact.HeatBudget.Controlled (m.fixedContact W φ q p r h u ht hp hd hg).field := by
  have hh : 0 < micro (L+1) B p.i := (r.pos 0).trans_eq r.start
  apply Contact.field_controlled _ (div_nonneg q.setup.bound hh.le)
  intro z
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let a := Readout.reference p
  let f := (m.rule W r a ⌊p.i.length⌋₊).flow r h.good.2.1.1 d
  let run := f.run d (restore W z) hp
    (h.clipped (point_mass p.size.length p.mass) _ _) hg
    (m.geometry W r (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 d ht rfl
      (seed_commutes φ (Seed.copy W 0) B p.i p.c _) _)
  exact Alarm.amplitude run u.k u.stop

end Critical.Shield.Method
