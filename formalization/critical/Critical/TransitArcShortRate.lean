import Critical.TransitArcShortSamples

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShortRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem short_integral {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    {k : ℕ} (he : Even k) (hm : ∀ z, |f z| ≤ A) : (∫ z, (f z)^k ∂μ) ≤ A^k := by
  refine le_trans (b := ∫ _ : Ω, A^k ∂μ) (integral_mono_of_nonneg
    (Eventually.of_forall (fun _ => he.pow_nonneg _)) (integrable_const _) ?_) ?_
  · filter_upwards with z
    exact (he.pow_abs (f z)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hm z) _)
  simp

theorem desk_moments {f b : ℝ → Modes.Sample (ℕ → Ω)}
    (hb : b r = s.gridPhase n x) (hf : f r = s.gridPhase (n+1) x)
    (hb' : b (shiftBy r σ u) = s.gridPhase n x') (hf' : f (shiftBy r σ u) = s.gridPhase (n+1) x')
    (i : Fin (s.grid.tiles n).n) (ha : 512 ≤ shortFund β N)
    (hc : ∀ z, |h.deskSlope h' n a L u i z| ≤ 64*shortFund β N^8 ∧
      |h.deskIncrement h' n a L u i z| ≤ 12*(shortFund β N^8)^3) :
    let c := s.grid.tiles n
    let t := s.grid.t (n+1)
    (∫ z, (cellSlope c b r t a L σ u i z)^2 ∂law₀) ≤ shiftMoment β N ∧
    (∫ z, (insertionSlope c b f r t a L σ u i z)^4 ∂law₀) ≤ Real.exp (β/4*N) := by
  obtain ⟨h₁,h₂⟩ := short_payment q.beta s.pos ha
  refine ⟨(short_integral (by decide : Even 2) ?_).trans h₁,
    (short_integral (by decide : Even 4) ?_).trans h₂⟩
  · intro z
    rw [cellSlope,hb,hb',h.desk_value,h'.desk_value,h'.desk_same h]
    exact (hc _).1
  intro z
  rw [insertionSlope,h.desk_change hb hf,h'.desk_change hb' hf',h'.desk_same h]
  exact (hc _).2

end Room
end Gauge
end Critical.Shield.Method.Vary
