import Critical.TransitArcSideMeasure
import Critical.TransitArcSideDot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideBaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

variable {n : ℕ} {Y F : ℝ → Modes.Sample (ℕ → Ω)}

theorem raw_price (hb : 0 < β) (hm : 0 < M) (h : 512 ≤ shortFund β M) :
    8*((4*shortFund β M^8)^4+(64*shortFund β M^8)^4) < shiftMoment β M := by
  let A := shortFund β M
  have ha : 0 < A := Real.exp_pos _
  have he : A^36 ≤ shiftMoment β M := by
    unfold A shortFund shiftMoment
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith only [mul_pos hb hm]
  have hx : (8:ℝ)*(4^4+64^4) < A^4 := lt_of_lt_of_le (by norm_num)
    (pow_le_pow_left₀ (by norm_num) h 4)
  refine lt_of_lt_of_le ?_ he
  change 8*((4*A^8)^4+(64*A^8)^4) < A^36
  linarith only [mul_lt_mul_of_pos_right hx (show 0 < A^32 by positivity)]

variable {Q Q' : (ℕ → Ω) → UnitTorusOperator}

def RawMoments (g : Gauge W φ m B M) (n : ℕ) (Y : Modes.Sample (ℕ → Ω))
    (a : Coordinates.Kinetic) (Q Q' : (ℕ → Ω) → UnitTorusOperator) (σ : ℝ) : Prop :=
  let t := g.grid.t (n+1)
  RawMoment (g.grid.tiles n) law₀ (Meter.changeScreen Y (g.grid.t n) t a Q) σ (shortFund β M^8) ∧
  RawMoment (g.grid.tiles n) law₀ Q' σ (shortFund β M^8)

theorem RawMoments.sides (v : g.ReplayWindow J d) (k : ShortBudget q B J Z M)
    (hn : n < g.grid.k) (hi : Trajectory.Body.Inside M x)
    (hx : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/2048) (hL : ‖L‖ ≤ 1) (hs : 0 < σ)
    (hp : Meter.Mark Q) (hq : Meter.Mark Q')
    (h : g.RawMoments n (g.gridPhase n x) a Q Q' σ) :
    g.SideMoments n (g.gridPhase n x) (g.gridPhase (n+1) x) a L Q Q' σ := by
  have hb : ‖a‖ ≤ β/1024 := ha.trans (by linarith only [q.beta])
  have ha' : ‖a‖ ≤ 1/8 := hb.trans (by linarith only [q.short])
  have hw := Real.sqrt_pos.mpr (g.grid.pos (n+1))
  have hu := Real.sqrt_le_one.mpr (g.grid.unit _ hn)
  have he := Real.sq_sqrt (g.grid.pos (n+1)).le
  have h₀ := g.room_end hi hx
  have hm := (g.gap_gridPhase hn.le hi hx hb).origin.transport_mark
    (g.gap_at_right hn hi hx hb).origin hp
  have hc := raw_price q.beta g.pos k.large
  exact ⟨h.1.implies hm hw hu he ha' hs (by positivity)
    (h₀.screen_pulse hi v k hn (Or.inl rfl) hx ha hL σ) hc,
    h.2.implies hq hw hu he ha' hs (by positivity)
      (h₀.screen_pulse hi v k hn (Or.inr rfl) hx ha hL σ) hc⟩

end Gauge
end Critical.Shield.Method.Vary
