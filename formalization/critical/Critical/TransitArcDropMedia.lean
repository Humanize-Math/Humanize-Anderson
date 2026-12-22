import Critical.TransitArcDropPlayback
import Critical.TransitArcDropMedium
import Critical.AlarmMassJumps

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDropMediaInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 210000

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



def CrossDecay (β κ : ℝ) : Prop :=
  0 < κ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {G F : KineticMatrix} (hG : matrixCube G (1/8)) (hF : matrixCube F (1/8))
      (p : Medium (matrixHeat F hF) (matrixKinetic G hG) (w^2) (β/2)),
      Decay.Prepared p.U w heatCost → p.Transfer w κ

theorem cross_decay (hb : 0 < β) : ∃ κ, CrossDecay β κ :=
  cross_transfer (half_pos hb) (by unfold heatCost; positivity)

namespace Room
variable {s} (h : s.Room (-N,x,0)) {n l : ℕ}

theorem desk_ref (n l : ℕ) :
    (h.play n l).ref = matrixKinetic h.data.G h.cube := by
  rw [play,base_ref]
  rfl

theorem desk_media (hn : n < s.grid.k) (hl : l = n ∨ l = n+1)
    (hx : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024)
    (ha' : ‖a‖ ≤ 1/8) (hk : CrossDecay β κ)
    (hπ : 2*Real.pi*Real.sqrt (s.grid.t (n+1)) ≤ 1) :
    let w := Real.sqrt (s.grid.t (n+1))
    ∃ p : Tape n → Medium (Meter.crossHeat ha') (matrixKinetic h.data.G h.cube) (w^2) (β/2),
      (∀ u, (p u).U = (h.play n l).V u) ∧
      (∀ u, ‖(p u).U‖ ≤ q.setup.potential/s.startTime) ∧
      (∀ u, (p u).Transfer w κ) := by
  intro w
  have hw : 0 < w := Real.sqrt_pos.mpr (s.grid.pos _)
  have he : w^2 = s.grid.t (n+1) := Real.sq_sqrt (s.grid.pos _).le
  have hu : w ≤ 1 := Real.sqrt_le_one.mpr (s.grid.unit _ hn)
  have hs : Meter.Secure (h.play n l) (w^2) a (w^2/(β/2)) := by
    rw [he]
    exact h.desk_safe hn hl hx ha
  have hh : l ≤ n+1 := by omega
  choose p hp using hs.cross_medium (half_pos q.beta) (h.desk_ref n l)
  refine ⟨p,hp,fun u => ?_,fun u => ?_⟩
  · rw [hp]
    exact (h.desk_estimate hn u).1 l hh
  refine hk.2 hw hu hπ h.cube (Trajectory.Body.cube (0,0,a) ha') _ ?_
  rw [hp]
  exact h.desk_prep hn hh u

theorem desk_impact (hn : n < s.grid.k) (hk : 0 < κ) (ha : ‖a‖ ≤ 1/8)
    (z : Tape n) (i : Fin (s.grid.tiles n).n)
    {p f : Medium (Meter.crossHeat ha) (matrixKinetic h.data.G h.cube)
      ((Real.sqrt (s.grid.t (n+1)))^2) (β/2)}
    (hp : p.U = (h.play n (n+1)).V z) (hf : f.U = (h.play n n).V z)
    (ht : p.Transfer (Real.sqrt (s.grid.t (n+1))) κ)
    (hu : f.Transfer (Real.sqrt (s.grid.t (n+1))) κ) :
    Impact (s.grid.tiles n) i p f (4*q.setup.M) (stateCost (β/2) κ) := by
  have hw := Real.sqrt_pos.mpr (s.grid.pos (n+1))
  have hs := Real.sqrt_le_one.mpr (s.grid.unit _ hn)
  refine cross_impact hw hs (half_pos q.beta) hk ht hu _ i
    (mul_nonneg (by norm_num) q.setup.nonneg) ?_ ?_
  · rw [hp,hf,Real.sq_sqrt (s.grid.pos _).le]
    exact (h.desk_estimate hn z).2.2
  intro v hv
  rw [hp,hf]
  let b := m.staged h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 n n
  have he : (h.play n (n+1)).V z - (h.play n n).V z = b.U (fun _ => true) z :=
    add_sub_cancel_left (b.start.V z) (b.U (fun _ => true) z)
  rw [he]
  exact (insertion_cell h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 n i z v hv).1

end Room
end Gauge
end Critical.Shield.Method.Vary
