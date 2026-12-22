import Critical.ContactVolumeBounds
import Critical.ContactEighthScalar

/-! Deterministic and second-moment estimates for one real scalar on
the actual noise product. Only the base mass requires a two-point
estimate. No second-moment estimate is needed at the shifted mass. -/
noncomputable section
namespace Critical.Shield.Method.Tilt
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmTiltMomentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}


open Alarm.Mass RealAxis.HeatSymbol

def amplitude (β N : ℝ) : ℝ :=
  Real.exp (6*N) + Real.exp (6*N)*(1/β)*Real.exp (6*N)

variable (W φ q m) (p : Record.Point N L) (s : Mesh q.setup N (micro (L+1) B p.i))
  (h : Ready φ (Seed.copy W 0) q L B N p.i)
  (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

include ht hp hd in
theorem control (x : ℝ) (u : SectionAt s) (hu : time u.s ≤ 1) :
    let a := physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube) h.1.good.2.1.1 s
    let X := Kernel.constant (courseField a u.k (-u.s))
    Measurable X ∧ ∀ z, |X z| ≤ amplitude β N := by
  intro a X
  let y := m.tapeContact W φ q p s h.1 ht hp hd u u.k
  let T := m.data W φ p.i s u.k
  have he (z) : y.field (T z) = courseField a u.k (-u.s) z :=
    m.read_field W φ q p s h.1 ht hp hd u z x
  have he' : X = fun z => (⟪e₀,y.field (T z) e₀⟫_ℂ).re := by
    funext z
    rw [he]
    rfl
  rw [he']
  refine ⟨Complex.continuous_re.measurable.comp ((innerSL ℂ e₀).measurable.comp
    ((y.field_meas e₀).comp (m.data_measurable W φ p.i s u.k))),?_⟩
  intro z
  have hV : y.b.V (T z) = (a.pre u.k).V z := by
    let d := p.kinetic
    let b := Readout.reference p
    let h₀ := h.1.good.2.1.1
    change (m.startAt p.i s B p.c d b h₀ u.k u.k).V (m.data W φ p.i s u.k z) =
      (m.live W φ p.i s B p.c d b h₀ u.k).start.V z
    cases u.k with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ p.i s B p.c d b h₀ (k+1) z k (Nat.le_succ k) (fun _ => true)
  have hc : ‖y.b.V (T z)‖ ≤ Real.exp (6*N) := by
    rw [hV]
    exact (physical_bound W φ m (matrixCube_of_upper p.symm p.cube) h.1.good.2.1.1
      s ht h.1 hp (point_mass p.size.length p.mass) x z u.k u.stop).trans h.2
  have h₁ := y.arc_bound (Real.exp_pos _).le (show y.S ≤ 1 from hu) (T z) hc
  rw [arcEntry,y.arc_field,(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,one_mul] at h₁
  exact (Complex.abs_re_le_norm _).trans h₁

include ht hp hd in
theorem variance_bound [StandardBorelSpace Ω] [Nonempty Ω]
    (hm : MovingProbes m) (x : ℝ) (u : SectionAt s) (hu : time u.s ≤ Real.log 2)
    (ho : LowOrders (physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube) h.1.good.2.1.1 s) P u.k (-u.s) p.g rates) :
    variance (Kernel.constant (courseField (physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube) h.1.good.2.1.1 s) u.k (-u.s))) (supply P) ≤ rates.L*p.g^2 := by
  let y := m.physicalContact W φ q p s h.1 u ht hp hd
  let b := m.atSection W φ q p s h.1 u ht hp hd
  have hc := m.physical_control W φ q p s h.1 ht hp hd u
  have hr := m.raw_covariant W φ q p s h.1 u ht hp hd hm
  have h₂ := m.physical_tensor W φ q p s h.1 ht hp hd (I := Fin 2) u x
  have hv := (y.pair_payment (Seed.product P) b rfl hr hc rates hu
    (g := p.g) (by rw [h₂]; exact ho.pair)).1
  exact (m.scalar_cost W φ q p s h.1 ht hp hd u x).1.symm.trans_le hv

end Critical.Shield.Method.Tilt

