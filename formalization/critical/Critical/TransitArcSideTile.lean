import Critical.TransitArcSidePrice
import Critical.TransitArcSideSamples
import Critical.TransitArcSideSquare

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideTileInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure SideTile (g : Gauge W φ m B M) (n : ℕ) (hn : n < g.grid.k)
    (d : GridDrop.Rates β C Z θ₁) (Y F : ℝ → Modes.Sample (ℕ → Ω))
    (r : ℝ) (a L : Coordinates.Kinetic) (σ u : ℝ) where
  ι : Cutoff
  start : GridDrop.SideLift (g.dropBudget d n hn) W φ m ι g.grid n (g.grid.tiles n)
    (cellSlope (g.grid.tiles n) Y r (g.grid.t (n+1)) a L σ u)
  stop : GridDrop.SideLift (g.dropBudget d n hn) W φ m ι g.grid n (g.grid.tiles n)
    (cellSlope (g.grid.tiles n) F r (g.grid.t (n+1)) a L σ u)
  live : Fin (g.grid.tiles n).n → Set (ℕ → Ω)
  meas : ∀ i, MeasurableSet (live i)
  rare : ∀ i, (law₀).real (live i) ≤ 2*Real.exp (-β*M)
  quiet : ∀ i z, (∀ l ∈ Alarm.Mass.neighborhood (g.grid.tiles n) i (Z*M+6), z ∉ live l) →
    |cellSlope (g.grid.tiles n) F r (g.grid.t (n+1)) a L σ u i z -
     cellSlope (g.grid.tiles n) Y r (g.grid.t (n+1)) a L σ u i z| ≤ Real.exp (-(β/2)*M)

variable {hn : n < g.grid.k}

theorem SideTile.variances (k : g.SideTile n hn d Y F r a L σ u)
    (ha : ShiftPrice β C Z θ₁ M) (hb : SidePrice β M Z)
    (hc : (g.dropBudget d n hn).cost ≤ (GridDrop.jump β M)^2)
    (h₀ : ∀ i, (∫ z, (cellSlope (g.grid.tiles n) Y r (g.grid.t (n+1)) a L σ u i z)^4 ∂law₀) ≤
      shiftMoment β M)
    (h₁ : ∀ i, (∫ z, (cellSlope (g.grid.tiles n) F r (g.grid.t (n+1)) a L σ u i z)^4 ∂law₀) ≤
      shiftMoment β M) :
    let t := g.grid.t (n+1)
    let X := measuredSlope Y r t a L σ u
    let T := measuredSlope F r t a L σ u
    variance X law₀ ≤ (GridDrop.envelope β M)^2 ∧
    variance (T-X) law₀ ≤ ((GridDrop.envelope β M)⁻¹)^4 := by
  have hw := Real.sqrt_pos.mpr (g.grid.pos (n+1))
  have hm : 1 ≤ shiftMoment β M := Real.one_le_exp_iff.mpr
    (mul_nonneg (div_nonneg q.beta.le (by norm_num)) g.pos.le)
  have he : (GridDrop.jump β M)^2 ≤ ((GridDrop.envelope β M)⁻¹)^4 := by
    unfold GridDrop.jump GridDrop.envelope
    rw [← Real.exp_neg,← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith
  let w := g.dropBudget d n hn
  have hs : 0 ≤ w.second :=
    add_nonneg (div_nonneg w.moment w.level.le)
      (mul_nonneg w.level.le (mul_nonneg (by positivity) w.rare))
  refine ⟨(k.start.single.square (Real.exp_pos _).le (fun i => k.start.initial hm i (h₀ i))
    (measured_cells _ hw Y r _ a L σ u)).trans ha,?_⟩
  refine ((k.stop.diff k.start).square hs ?_ ?_).trans (hc.trans he)
  · intro i
    exact k.stop.increment k.start i (show 0 < Z*M+6 by have := d.sep; have := g.pos; positivity)
      k.meas k.rare (h₁ i) (h₀ i) (k.quiet i) hb
  intro z
  simp only [Pi.sub_apply,measured_cells (g.grid.tiles n) hw,Finset.sum_sub_distrib,mul_sub]

end Gauge
end Critical.Shield.Method.Vary
