import Critical.TransitArcShiftedPack
import Critical.MeterManySteps

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReplayGateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth


open VaryMatrix
open scoped ContinuousMap

namespace Room
variable {s} (h : s.Room (-N,x,0)) {x' : State} (h' : s.Room (-N,x',0)) {n l : ℕ}

local notation "Tape₀" => Critical.Shield.Method.Tape

local notation "τₗ" => s.grid.t (l+1)
local notation "δ₀" => 10*q.setup.δ
local notation "par" => fun x : State => ((-N,x,0) : ℝ × State × State)

def deskTest (n l : ℕ) :=
  m.test s.grid h.symbol ⌊N⌋₊ l (h.play n l)

def deskMask (n l : ℕ) :=
  (m.replay s.grid h.symbol n ⌊N⌋₊).m l (h.play n l)

theorem desk_gap (hl : l < s.grid.k) (z : Tape₀ n) :
    Screen.Lower h.symbol (Screen.form ((h.play n l).A z)) τₗ δ₀ :=
  m.replay_gap h.data.i s.grid B h.data.c h.data.kinetic s.rolling_good.2.1.1 n
    h.cube s.width rfl h.standard s.rolling_good z (h.read_clip n z) l hl

private def two_tests {n : ℕ} (a b : Choice (Tape₀ n)) (z : Tape₀ n) : Choice Bool where
  F i y := if i = true then a.F z y else b.F z y
  measurable := Measurable.ite (measurable_fst (measurableSet_singleton true))
    ((a.measurable.comp measurable_prodMk_left).comp measurable_snd)
    ((b.measurable.comp measurable_prodMk_left).comp measurable_snd)
  range i y := by
    split
    · exact a.range _ _
    · exact b.range _ _

private theorem adjusted {n : ℕ} (m : Method q.setup) {t E L : ℝ} (a b : Choice (Tape₀ n)) (z : Tape₀ n)
    (η : Tape₀ n → C(UnitTorus,ℝ)) (ht : 0 < t) (hl : 0 ≤ L) (hs : Switch L)
    (he : ∀ y, |a.F z y - b.F z y| ≤ E) (x : UnitTorus) :
    |a.mask m.d ht η z x - b.mask m.d ht η z x| ≤ 2*L*E := by
  let c := two_tests a b z
  let ξ : Bool → C(UnitTorus,ℝ) := fun _ => η z
  have hh := c.mask_diff m.d ht ξ (u := true) (v := false)
    (x := x) (E := E) hs hl rfl (fun y _ => he y)
  exact hh


local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

theorem desk_decision_gap (hl : l < s.grid.k) (z : Tape₀ n) :
    Screen.Lower (decisionMatrix) (Screen.form ((h.play n l).A z)) τₗ δ₀ := by
  rw [← h.decision_pick]
  exact (Frozen.above (hd₀) q.setup.small h.symbol).lower (s.grid.pos _) (h.desk_gap hl z)

theorem desk_decision (hl : l < s.grid.k) (z : Tape₀ n) :
    (h.deskTest n l).F z =
      (m.rawTest s.grid (decisionMatrix) ⌊N⌋₊ l (h.play n l)).F z := by
  rw [deskTest,m.test_on_gap _ _ _ _ _ _ (h.desk_gap hl z),sensorRef,h.decision_pick]

variable (hn : n < s.grid.k) (hln : l ≤ n) (z : Tape₀ n)
include hn hln in
theorem desk_gate {η : ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (hG : ∀ i j, |h.data.G i j - h'.data.G i j| ≤ ε)
    (hk : ε*s.reserve ≤ η)
    (hv : ‖(h.play n l).V z - (h'.play n l).V z‖ ≤ η) :
    Above (decisionMatrix) ((h.play n l).A z) (decisionMatrix) ((h'.play n l).A z) τₗ (17*η*(τₗ/δ₀)) := by
  have hj : l < s.grid.k := hln.trans_lt hn
  have ht := s.grid.pos (l+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have hc := compare_selected ht hd q.setup.small h.cube h'.cube ((congrArg Modes.Kinetic.D (h.desk_ref n l))) ((congrArg Modes.Kinetic.D (h'.desk_ref n l)))
    (h'.desk_gap hj z) hε hG
    (h.decision_pick.trans h'.decision_pick.symm) hv ((h'.desk_estimate hn z).1 l (Nat.le_succ_of_le hln))
  rw [show matrixHeat h.data.G h.cube = h.symbol from rfl, h.decision_pick,
    show matrixHeat h'.data.G h'.cube = h'.symbol from rfl, h'.decision_pick] at hc
  refine hc ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) s.startTime_pos.le) hε).trans hk
  have hs : δ₀/τₗ ≤ s.reserve := by
    exact (div_le_div_of_nonneg_right
      (show δ₀ ≤ q.setup.potential+1 by linarith only [q.setup.small,q.setup.bound]) ht.le).trans
      (div_le_div_of_nonneg_left (add_nonneg q.setup.bound zero_le_one)
        s.startTime_pos (s.grid.first _ hj))
  have hh := (mul_le_mul_of_nonneg_left hs hε).trans hk
  rw [← mul_div_assoc,div_le_iff₀ ht] at hh
  rwa [← mul_div_assoc,le_div_iff₀ hd]

include hn hln in
theorem desk_mask_matrix {η L : ℝ} (hl : 0 ≤ L) (hs : Switch L)
    {ε : ℝ} (hε : 0 ≤ ε) (hG : ∀ i j, |h.data.G i j - h'.data.G i j| ≤ ε)
    (hk : ε*s.reserve ≤ η)
    (hv : ‖(h.play n l).V z - (h'.play n l).V z‖ ≤ η) :
    ∀ x, |h.deskMask n l z x - h'.deskMask n l z x| ≤ Gauge.gateRate m L*τₗ*η := by
  have hj : l < s.grid.k := hln.trans_lt hn
  have ht := s.grid.pos (l+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hv
  have h₁ := desk_gate h h' hn hln z hε hG hk hv
  have h₂ := desk_gate h' h hn hln z hε
    (fun i j => by rw [abs_sub_comm]; exact hG i j) hk
    (by rwa [norm_sub_rev])
  have ht₁ : ∀ x, |(h.deskTest n l).F z x - (h'.deskTest n l).F z x| ≤
      (L/m.H+L/δ₀)*((17*η*(τₗ/δ₀))*(2*m.H+1+6*δ₀)) := by
    rw [h.desk_decision hj z,h'.desk_decision hj z]
    exact decision_change (d := h.play n l) (e := h'.play n l) (z := z)
      ht hd (by positivity : 0 ≤ 17*η*(τₗ/δ₀)) (h.desk_decision_gap hj z) (h'.desk_decision_gap hj z)
      h₁ h₂ (m.probes _) m.pos hl hs (m.width.B*Real.sqrt τₗ) (m.C*(⌊N⌋₊:ℝ)*Real.sqrt τₗ)
  intro x
  exact (adjusted m (h.deskTest n l) (h'.deskTest n l) z (jitter s.grid n ⌊N⌋₊ l)
    (Real.sqrt_pos.mpr ht) hl hs ht₁ x).trans_eq (by unfold Gauge.gateRate; ring)

include hn hln in
theorem desk_mask {η L : ℝ} (hl : 0 ≤ L) (hs : Switch L)
    (hk : dist (par x) (par x')*s.reserve ≤ η)
    (hv : ‖(h.play n l).V z - (h'.play n l).V z‖ ≤ η) :
    ∀ x, |h.deskMask n l z x - h'.deskMask n l z x| ≤ Gauge.gateRate m L*τₗ*η :=
  desk_mask_matrix h h' hn hln z hl hs dist_nonneg (h.matrix_dist h') hk hv

end Room
end Gauge
end Critical.Shield.Method.Vary
