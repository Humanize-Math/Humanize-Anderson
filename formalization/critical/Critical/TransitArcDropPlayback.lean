import Critical.FastDropLive
import Critical.OriginReadTape
import Critical.ContactArcTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDropPlaybackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room
variable {s} (h : s.Room (-N,x,0)) {n l : ℕ}

local notation "ω₀" => Real.sqrt (s.grid.t (n+1))

theorem desk_pre (n : ℕ) (z : ℕ → Ω) :
    (h.play n n).V (m.restoredTape W φ h.data.i s.grid n z) = (s.gridPhase n x).V z := by
  rw [h.gridPhase_eq]
  cases n with
  | zero => rfl
  | succ k =>
    exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 (k+1) (restore W z) k (Nat.le_succ k) (fun _ => true)

theorem desk_post (n : ℕ) (z : ℕ → Ω) :
    (h.play n (n+1)).V (m.restoredTape W φ h.data.i s.grid n z) =
      (s.gridPhase (n+1) x).V z := by
  rw [h.gridPhase_eq]
  exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 n (restore W z) n le_rfl (fun _ => true)

theorem desk_estimate (hn : n < s.grid.k) (z : Tape n) :
    (∀ l ≤ n+1, ‖(h.play n l).V z‖ ≤ q.setup.potential/s.startTime) ∧
    Screen.Lower h.symbol (Screen.form ((h.play n (n+1)).A z)) (s.grid.t (n+1)) (10*q.δ) ∧
    ‖(h.play n (n+1)).V z - (h.play n n).V z‖ ≤ 4*q.setup.M/s.grid.t (n+1) := by
  let b := base h.data.i B h.data.c h.data.kinetic n
  let h₀ := s.rolling_good.2.1.1
  let f := (m.replay s.grid h.symbol n (⌊N⌋₊:ℝ)).flow s.grid h₀ b
  let d := f.run b z h.standard (h.read_clip n z) s.rolling_good
    (m.replay_geometry h.data.i s.grid B h.data.c h.data.kinetic h₀ n h.cube s.width rfl z)
  have he : d.t (n+1) = s.grid.t (n+1) := f.time b _
  refine ⟨fun l hl => Alarm.amplitude d l (hl.trans hn),?_,?_⟩
  · exact d.evolution.at_radius hn he.le (by
      rw [he]
      exact le_mul_of_one_le_left (s.grid.pos _).le (by linarith only [q.setup.pos]))
  let u := m.staged h.data.i s.grid B h.data.c h.data.kinetic h.symbol h₀ n n
  change ‖u.start.V z + u.U (fun _ => true) z - u.start.V z‖ ≤ _
  rw [add_sub_cancel_left]
  exact d.increment n hn

theorem desk_prep (hn : n < s.grid.k) (hl : l ≤ n+1) (z : Tape n) :
    Decay.Prepared ((h.play n l).V z) (Real.sqrt (s.grid.t (n+1))) heatCost := by
  refine tape_cost_closed h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 n s.width s.rolling_good l (hl.trans hn)
    (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ z
  rw [Real.sq_sqrt (s.grid.pos _).le]
  exact s.grid.increasing hl hn

theorem desk_safe (hn : n < s.grid.k) (hl : l = n ∨ l = n+1)
    (hx : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024) :
    Meter.Secure (h.play n l) (s.grid.t (n+1)) a (s.grid.t (n+1)/(β/2)) := by
  have hb : β ≤ 1 := by linarith only [q.short]
  have hg : matrixCube h.data.G (β/1024) := by rw [h.point_eq.2.2]; exact Trajectory.Body.cube x hx
  refine (Meter.safe_of_lower (s.grid.pos _) q.beta hb s.step h.cube hg ha ?_).origin
  intro z
  rcases hl with h' | h' <;> subst l
  · exact h.play_gap hn z
  · exact (h.desk_estimate hn z).2.1

end Room
end Gauge
end Critical.Shield.Method.Vary
