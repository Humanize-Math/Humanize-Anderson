import Critical.OriginReadControlled
import Critical.OriginReadAction

/-! The screened response of the replayed input coincides with the
original response on the whole interval before the next insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orReadTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer.Residual

theorem read_clip (j : ℕ) (z : Tape j) :
    s.startTime*‖(base h.data.i B h.data.c h.data.kinetic j).V z‖ ≤ 1/8 := by
  change s.startTime*‖-initialEffectivePotential B h.data.i.strength h.data.i.ε
    (h.data.c-1) (z 0)‖ ≤ 1/8
  rw [norm_neg]
  refine (mul_le_mul_of_nonneg_left (initialEffectivePotential_norm_le (s.start 0).hb.le
    _ _ _) s.startTime_pos.le).trans ?_
  rw [data,(values h.pos w.2.1 h.inside).1,div_eq_mul_inv,← one_div,Seed.inv_sq,
    record_length,add_comm]
  exact h.clip


theorem replay_face (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (z : Tape j) :
    ‖(h.play j j).V z‖ ≤ q.setup.potential/s.startTime ∧
    Screen.Lower h.symbol (Screen.form ((h.play j j).A z)) (time (-y)) (10*q.δ) := by
  let b := base h.data.i B h.data.c h.data.kinetic j
  let hn := s.rolling_good.2.1.1
  let f := (m.replay s.grid h.symbol j (⌊A⌋₊:ℝ)).flow s.grid hn b
  let d := f.run b z h.standard (h.read_clip j z) s.rolling_good
    (m.replay_geometry h.data.i s.grid B h.data.c h.data.kinetic hn j h.cube s.width rfl z)
  have he : d.t j = s.grid.t j := f.time b j
  let ha := s.grid.onArc hj hy
  exact ⟨Alarm.amplitude d j hj,d.evolution.at_radius hj (he.le.trans ha.before)
    (by rw [he]; exact ha.after)⟩

private theorem read_gap {A : Hamiltonian} {a : RealAxis.HeatSymbol} {s δ : ℝ}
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


def readTape (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) : Contact (Tape j) β where
  s := -y
  b := h.play j j
  a := h.symbol
  principal := by
    unfold play
    rw [base_ref]
    exact matrixKinetic_eq_heat h.cube
  pos := q.beta
  gap z := read_gap (h.replay_face hj hy z).2 s.step

theorem read_bound (hA : A ≤ -w.1) (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hn : 1 ≤ A) (hx : (time (-y))^2/h.data.i.ε^4 ≤ A^(1/8:ℝ)) (z : Tape j) :
    let a := h.readTape hj hy
    a.S*‖a.b.V z‖ ≤ replayCost q 2 B*A := by
  intro a
  have hu : A^(1/8:ℝ) ≤ A := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/8:ℝ) ≤ 1)
  have he : a.S/h.data.i.ε^2 ≤ A := by
    have hh : (a.S/h.data.i.ε^2)^2 ≤ A := by
      rw [div_pow,← pow_mul]
      exact hx.trans hu
    nlinarith only [hh,hn]
  have hs := a.positive
  have hi := h.data.i.positive
  refine (mul_le_mul_of_nonneg_left (h.replay_face hj hy z).1 hs.le).trans ?_
  rw [show a.S*(q.setup.potential/s.startTime) =
    (q.setup.potential/s.startTime*h.data.i.ε^2)*(a.S/h.data.i.ε^2) by field_simp [hi.ne',s.startTime_pos.ne'];ring]
  exact mul_le_mul ((h.mass_spread hA).trans (le_abs_self _)) he (by positivity) (abs_nonneg _)

theorem read_exact (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (f g : H) (z : ℕ → Ω) :
    let a := h.readTape hj hy
    let b := h.contact hj hy
    exactPair b f g z = exactPair a f g (m.restoredTape W φ h.data.i s.grid j z) := by
  intro a b
  let v := restore W z
  let t := h.deck j v
  have hh (l) : (h.play l l).V (h.deck l v) = (h.stage l).V v := by
    cases l with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 (k+1) v k (Nat.le_succ k) (fun _ => true)
  have ht : a.b.V t = b.b.V z := hh j
  change exactPair b f g z = exactPair a f g t
  rw [exactPair,exactPair,← b.field_eq,← a.field_eq,ht]
  rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
