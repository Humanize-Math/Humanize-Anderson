import Critical.TransitArcReplayLayer
import Critical.TransitArcReplayNormalize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReplayBoundsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room
variable {s} (h : s.Room (-N,x,0)) {x' : State} (h' : s.Room (-N,x',0)) {n l : ℕ}

local notation "Tape₀" => Critical.Shield.Method.Tape

local notation "τₗ" => s.grid.t (l+1)
local notation "δ₀" => 10*q.setup.δ
local notation "par" => fun x : State => ((-N,x,0) : ℝ × State × State)


variable {X E : ℝ}
local notation "w₀" => Real.sqrt (s.grid.t (n+1))
local notation "g₀" => gateRate m switch_exists.choose

variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

theorem desk_support (i : Fin (s.grid.tiles n).n) (z : Tape₀ n) (f : UnitTorusL2)
    (hf : Alarm.Inside f ((s.grid.tiles n).center i) w₀) :
    Alarm.Inside (Meter.replayIncrement (h.play n n) (h.play n (n+1)) z f)
      ((s.grid.tiles n).center i) (2*w₀) := by
  let b := m.staged h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 n n
  have he : (h.play n (n+1)).V z - (h.play n n).V z = b.U (fun _ => true) z :=
    add_sub_cancel_left (b.start.V z) (b.U (fun _ => true) z)
  rw [Meter.replayIncrement,he]
  exact (insertion_cell h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 n i z f hf).1

theorem desk_bounds (hn : n < s.grid.k)
    (hx : ‖kinetic x‖ ≤ β/1024) (hx' : ‖kinetic x'‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hL : ‖L‖ ≤ 1) (hs : 1/X^3 ≤ β/2048)
    (hd : 1/(β/2/2) ≤ X) (hV : q.setup.potential/s.startTime ≤ X)
    (hπ : 2*Real.pi*w₀ ≤ 1) (p : h.ReplayStep h' n X u)
    (hk : ∀ i j, |u⁻¹| * |G x' i j-G x i j| ≤ 2)
    (hi : 1/s.grid.t (n+1) ≤ X) (hn' : 1 ≤ (⌊N⌋₊:ℝ))
    (hR : m.cellRadius s.grid ⌊N⌋₊ n ≤ Z*N*w₀/16)
    (hX : X^79 ≤ Real.exp (C*N))
    (hb : Meter.ReplayRate (β/2) heatCost E κ) (hE : E ≤ X) (hκ : θ₁ ≤ κ/2) :
    CellBounds (s.grid.tiles n) C Z θ₁ N (h.deskSlope h' n a L u) ∧
    CellBounds (s.grid.tiles n) C Z θ₁ N (h.deskIncrement h' n a L u) := by
  have h₀ := h.desk_pair h' hn (Or.inl rfl) hx hx' ha hL hs hd hV hπ p hk
  have h₁ := h.desk_pair h' hn (Or.inr rfl) hx hx' ha hL hs hd hV hπ p hk
  have ht := Real.sq_sqrt (s.grid.pos (n+1)).le
  have hu (i : Fin (s.grid.tiles n).n) (R : ℝ) (hr : Z*N*w₀/8 ≤ R) (z z' : Tape₀ n)
      (hz : ∀ l, ∀ x ∈ testing R ((s.grid.tiles n).center i), (z l x).re = (z' l x).re) :
      let U := h.deskSlope h' n a L u i
      let V := h.deskIncrement h' n a L u i
      let F := Real.exp (C*N)*Real.exp (-θ₁*(R/w₀))
      |U z| ≤ Real.exp (C*N) ∧ |U z - U z'| ≤ F ∧
      |V z| ≤ Real.exp (C*N) ∧ |V z - V z'| ≤ F := by
    have hc : m.cellRadius s.grid ⌊N⌋₊ n ≤ R/2 := by linarith only [hR,hr]
    obtain ⟨hw,hh⟩ := h.desk_agree hn hn' hc z z' hz
    have hh' := (h'.desk_agree hn hn' hc z z' hz).2
    obtain ⟨hu₀,hu₁,hv₀,hv₁⟩ := Meter.replay_normalize h₀ h₁ hb hE hw
      (hh _ (Or.inl rfl)) (hh _ (Or.inr rfl)) (hh' _ (Or.inl rfl)) (hh' _ (Or.inr rfl))
      (h.desk_support (n:=n) i z) (h'.desk_support (n:=n) i z) ht hi
    have he : X^79*Meter.replayTail κ R w₀ ≤ Real.exp (C*N)*Real.exp (-θ₁*(R/w₀)) := by
      have hp : 0 ≤ R := by linarith only [hw,h₀.width]
      rw [Meter.replayTail,neg_mul]
      exact mul_le_mul hX (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right hκ (div_nonneg hp h₀.width.le))))
        (Real.exp_pos _).le (Real.exp_pos _).le
    exact ⟨hu₀.trans hX,hu₁.trans he,hv₀.trans hX,hv₁.trans he⟩
  exact ⟨⟨fun i z => (hu i _ le_rfl z z (fun _ _ _ => rfl)).1,
      fun i R hr z z' hz => (hu i R hr z z' hz).2.1⟩,
    ⟨fun i z => (hu i _ le_rfl z z (fun _ _ _ => rfl)).2.2.1,
      fun i R hr z z' hz => (hu i R hr z z' hz).2.2.2⟩⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
