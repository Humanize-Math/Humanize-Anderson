import Critical.TransitArcReplayField

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReplayLayerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem desk_pair (hn : n < s.grid.k) (hl : l = n ∨ l = n+1)
    (hx : ‖kinetic x‖ ≤ β/1024) (hx' : ‖kinetic x'‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hL : ‖L‖ ≤ 1) (hs : 1/X^3 ≤ β/2048)
    (hd : 1/(β/2/2) ≤ X) (hV : q.setup.potential/s.startTime ≤ X)
    (hπ : 2*Real.pi*w₀ ≤ 1) (p : h.ReplayStep h' n X u)
    (hk : ∀ i j, |u⁻¹| * |G x' i j-G x i j| ≤ 2) :
    Meter.ReplayPair (h.play n l) (h'.play n l) h.data.G h'.data.G a L
      w₀ (s.grid.t (n+1)) (β/2) heatCost X u := by
  have hw := Real.sqrt_pos.mpr (s.grid.pos (n+1))
  have hl' : l ≤ n+1 := by omega
  have hA (v : ℝ) (hv : 0 < v) (hv' : v ≤ 1/X^3) : ‖a+v • L‖ ≤ β/1024 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hv.le]
    linarith only [ha,hv'.trans hs,mul_le_of_le_one_right hv.le hL]
  refine ⟨p.large,half_pos q.beta,hd,hw,Real.sqrt_le_one.mpr (s.grid.unit _ hn),hπ,
    (Real.sq_sqrt (s.grid.pos _).le).symm.le,p.pos,p.short,h.cube,?_,h'.cube,
    congrArg Modes.Kinetic.D (h.desk_ref n l),congrArg Modes.Kinetic.D (h'.desk_ref n l),
    ?_,fun z => ((h.desk_estimate hn z).1 l hl').trans hV,?_,?_,?_,?_,
    ha.trans (by linarith only [q.short]),hL,h.desk_safe hn hl hx
      (ha.trans (by linarith only [q.beta])),h'.desk_safe hn hl hx' (hA u p.pos p.short),
    fun v hv hv' => h.desk_safe hn hl hx (hA v hv hv')⟩
  · rw [h.point_eq.2.2]
    exact Trajectory.Body.cube x (hx.trans (by linarith only [q.short]))
  · rw [h.point_eq.2.2,h'.point_eq.2.2]; exact hk
  · intro z
    rw [abs_inv,abs_of_pos p.pos,inv_mul_le_iff₀ p.pos,mul_comm]
    exact p.history hn hl' z
  · intro z ψ k g hg
    exact h.desk_prep hn hl' z g hg
  · intro z ψ k g hg
    exact h'.desk_prep hn hl' z g hg
  intro v hv hv' z ψ k g hg
  exact p.shifted_cost hn hl' z hv hv' g hg

end Room
end Gauge
end Critical.Shield.Method.Vary
