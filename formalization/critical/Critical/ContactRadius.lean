import Critical.ContactSteps
import Critical.MaskGap

/-! The screened lower bound throughout an insertion interval.
The contact radius need not itself be a vertex of the mesh. -/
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

open RealAxis.HeatSymbol

structure SectionAt {β N τ : ℝ} {a : Setup β} (r : Mesh a N τ) where
  k : ℕ
  stop : k ≤ r.k
  s : ℝ
  before : r.t k ≤ time s
  after : time s ≤ (1+10*a.δ/2)*r.t k
  short : time s ≤ Real.exp (-2*β*N)

variable (u : SectionAt r)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)

include h ht hp in
theorem reached_lower (z : ℕ → Ω) :
    Screen.Lower (Readout.reference p)
      (Screen.form ((m.reached W φ q p r h u.k).start.A z)) (time u.s) (10*q.δ) := by
  let G := matrixCube_of_upper p.symm p.cube
  let b := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let y := restore W z
  exact m.gap W r G h.good.2.1.1 b ht h.good rfl hp
    (seed_commutes φ (Seed.copy W 0) B p.i p.c p.kinetic) y
    (h.clipped (point_mass p.size.length p.mass) p.kinetic y)
    u.k u.stop (time u.s) u.before u.after

private theorem contact_gap {A : Hamiltonian} {a : RealAxis.HeatSymbol} {s δ : ℝ}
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

def physicalContact (hd : β ≤ 10*q.δ) : Contact (ℕ → Ω) β where
  s := u.s
  b := (m.reached W φ q p r h u.k).start
  a := Readout.reference p
  principal := by
    let l := m.rule W r (Readout.reference p) ⌊p.i.length⌋₊
    let b := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
    exact (congrArg Modes.Kinetic.D (l.principal r h.good.2.1.1 b u.k)).trans
      (matrixKinetic_eq_heat (matrixCube_of_upper p.symm p.cube))
  pos := q.setup.beta
  gap z := contact_gap (m.reached_lower W φ q p r h u ht hp z) hd

end Critical.Shield.Method
