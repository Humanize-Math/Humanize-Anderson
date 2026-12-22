import Critical.TransitArcReplayBounds
import Critical.TransitArcCellClipped
import Critical.MeterAccount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReplayBeginInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem desk_first (z : Tape₀ n) :
    ‖(h'.play n 0).V z-(h.play n 0).V z‖ ≤
      B/(Real.exp (-N))^2/(1/Real.sqrt N) * |x'.2.1-x.2.1| + |x'.1-x.1| :=
  h'.firstDeck_dist h (fun _ => z 0)

theorem desk_initial (ha : s.Account E) (z : Tape₀ n) :
    ‖(h'.play n 0).V z-(h.play n 0).V z‖ ≤ E^4*dist (par x') (par x) := by
  have hn := s.pos
  have h₀ : Real.sqrt N ≤ E := by
    refine le_trans (b := N) (Real.sqrt_le_iff.mpr ⟨hn.le,?_⟩) ?_
    · nlinarith only [s.large]
    rw [ha.ambient]
    linarith only [hn,Real.add_one_le_exp (2*N)]
  have he : B/(Real.exp (-N))^2/(1/Real.sqrt N) = B*E*Real.sqrt N := by
    rw [ha.ambient,Real.exp_neg,inv_pow,div_inv_eq_mul,one_div,div_inv_eq_mul,two_mul,
      Real.exp_add,sq]
  have h₁ : |x'.2.1-x.2.1| ≤ dist (par x') (par x) := by
    have hh := h'.coupling_dist h
    rwa [h'.point_eq.2.1,h.point_eq.2.1] at hh
  have h₂ : |x'.1-x.1| ≤ dist (par x') (par x) := by
    have hh := h'.mass_dist h
    rwa [h'.point_eq.1,h.point_eq.1] at hh
  have hp := ha.pos
  have hb := (s.start 0).hb
  have h₃ : B*E*Real.sqrt N ≤ E^3 := by
    rw [show E^3 = E*E*E by ring]
    gcongr
    exact ha.clip
  have h₄ : E^3+1 ≤ E^4 := by
    linarith only [mul_le_mul_of_nonneg_right ha.large (show 0 ≤ E^3 by positivity),
      one_le_pow₀ (n:=3) ha.one]
  refine (h.desk_first h' z).trans ?_
  rw [he]
  refine (add_le_add (mul_le_mul h₃ h₁ (abs_nonneg _) (by positivity)) h₂).trans ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right h₄ dist_nonneg

theorem begin_step (ha : s.Account E)
    (hx : X = Real.exp (historyExponent m*N)*E^6)
    (hx' : 256 ≤ X) (hg : g₀ ≤ X) (hu : 0 < u) (hs : u ≤ 1/X^3)
    (hy : dist (par x') (par x) ≤ E^2*u) :
    h.ReplayStep h' n X u := by
  have hp := ha.pos
  have h₀ : Real.exp (historyExponent m*N)*(E^4*dist (par x') (par x)) ≤ X*u := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
      (show 0 ≤ E^4 by positivity)) (Real.exp_pos (historyExponent m*N)).le).trans_eq ?_
    rw [hx]; ring
  refine ⟨hx',hg,hu,hs,?_,fun z => (mul_le_mul_of_nonneg_left (h.desk_initial h' ha z)
    (Real.exp_pos _).le).trans h₀⟩
  rw [mul_comm (dist _ _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha.reserve dist_nonneg)
    (Real.exp_pos _).le).trans h₀

end Room
end Gauge
end Critical.Shield.Method.Vary
