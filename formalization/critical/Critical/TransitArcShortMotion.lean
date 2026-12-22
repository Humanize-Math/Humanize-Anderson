import Critical.TransitArcShortInitial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShortMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem desk_motion (hn : n < s.grid.k) (hl : l ≤ n+1)
    (hu : 0 < u) (hj : 0 ≤ J) (hb : B*Real.sqrt N*J+J ≤ A)
    (ha : 2*(q.setup.potential+1) ≤ A) (he : (2*(1+amplification m))^(n+1) ≤ A)
    (hm : |x'.1-x.1| ≤ J/(Real.exp (-N))^2*u)
    (hc : |x'.2.1-x.2.1| ≤ J*u)
    (hk : ∀ i j, |u⁻¹| * |G x' i j-G x i j| ≤ 2) :
    Meter.ScaledMotion (h.play n l) (h'.play n l) (s.grid.t (n+1)) u (A^2) := by
  have ht := s.startTime_pos
  have hp := q.setup.bound
  have hA : 0 ≤ A := by linarith only [hp,ha]
  refine ⟨sq_nonneg _,?_,?_⟩
  · intro z
    have hh := short_scale s hn (Nat.zero_le _) hA he
    rw [pow_zero,one_mul] at hh
    exact ((h.desk_estimate hn z).1 l hl).trans ((div_le_div_of_nonneg_right
      (by linarith only [hp,ha]) ht.le).trans hh)
  intro z
  have hg (i j) : |h'.data.G i j-h.data.G i j| ≤ 2*u := by
    rw [h'.point_eq.2.2,h.point_eq.2.2,mul_comm]
    have hh := hk i j
    rwa [abs_inv,abs_of_pos hu,inv_mul_le_iff₀ hu] at hh
  have hr : 2*u*s.reserve ≤ u*(A/s.startTime) := by
    rw [reserve,mul_comm 2 u,mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha ht.le) hu.le
  have hv := h'.desk_scaled h hn z hl (by positivity) hg hr (h.desk_start_small h' hu hj hb hm hc z)
  rw [abs_inv,abs_of_pos hu,inv_mul_le_iff₀ hu]
  rw [mul_left_comm] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (short_scale s hn hl hA he) hu.le)

end Room
end Gauge
end Critical.Shield.Method.Vary
