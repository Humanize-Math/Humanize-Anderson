import Critical.TransitArcTurnRate
import Critical.TransitArcLoopJump
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTurnSumInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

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


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}



open Cubic.Feed (packet limitAt contrastPath relativeJumps Wide)
local notation "dir" => TwoLoop.Return.Difference.direction


open Cubic.Feed (cubicGap)

variable {tick : ℕ → ℝ} {V : ℕ → ℝ → Cubic.Channels (ℕ → Ω)}
  {Y : ℕ → ℝ → Coordinates.Kinetic}
local notation "η" => Tangent.Origin.root N

def EdgeInfo (μ : Measure (ℕ → Ω)) (U V : Cubic.Channels (ℕ → Ω))
    (J : Coordinates.Kinetic) (z N σ : ℝ) :=
  Cubic.Warm.Turns μ U V (radiusTime z) (1/N^9) σ ∧
  (∀ k : Grid 4, Low k → ‖(metricSymbol J k : ℂ)‖ ≤ Tangent.Origin.root N^14*σ) ∧
  ∀ l, Cubic.damping (radiusTime z) l * ‖Cubic.Feed.C μ V l‖ ≤ 1/Tangent.Origin.root N^99

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem edge_info (a : RealAxis.HeatSymbol) {U V : Cubic.Channels (ℕ → Ω)} {z : ℝ}
    (hu : Evidence law₀ U (radiusTime z) N σ)
    (hv : Evidence law₀ V (radiusTime z) N σ)
    (ht : radiusTime z ≤ 1/16) (hn : Wide N) (hs : 0 ≤ σ)
    (h : Cubic.Warm.Turns law₀ U V (radiusTime z) (1/N^9) σ) :
    EdgeInfo law₀ U V (Tangent.Match.project (Cubic.paired law₀ U)) z N σ := by
  obtain ⟨X,hx,hb,hc,_⟩ := hv
  refine ⟨h,fun _ hk => hu.trace ht hn hs hk,fun l => ?_⟩
  exact (hc.small_lines hx hb hn hs a 0 l).2.1

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pay_turns (a : RealAxis.HeatSymbol) (hn : Wide N) (hs : 0 < σ)
    (hk : ((Finset.Ico i j).card:ℝ) ≤ N^2/8)
    (hy : Cubic.jumps tick Y i j ≤ σ/N)
    (he : ∀ n ∈ Ico i j, let z := tick (n+1)
      EdgeInfo law₀ (V n z) (V (n+1) z) (Y n z) z N σ) :
    JumpControl law₀ a V Y tick i j r N σ := by
  let fee (n : ℕ) := 1/N^2 + (η)^6/σ * ‖Y (n+1) (tick (n+1)) - Y n (tick (n+1))‖
  have hh : 0 < η := by linarith only [hn.2.1]
  have ht : ∑ n ∈ Finset.Ico i j, fee n ≤ 1/4 := by
    unfold fee
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    exact Cubic.Feed.turn_sum_price hn hs hk hy
  constructor
  · intro p q l
    refine le_trans (Finset.sum_le_sum ?_) ht
    intro n hₙ
    obtain ⟨hx,hd,hc⟩ := he n (Finset.mem_Ico.mp hₙ)
    have hl : Low (dir p q) := TwoLoop.Return.Difference.direction_bound p q
    exact Cubic.Feed.turn_pair hn hs hl hx (hd _ hl) (hc l) a (Y (n+1) (tick (n+1)))
  intro k l j'
  refine le_trans (Finset.sum_le_sum ?_) ht
  intro n hₙ
  exact (Cubic.Feed.turn_third hn hs (he n (Finset.mem_Ico.mp hₙ)).1 k l j' r).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (norm_nonneg _)))

end Room
end Gauge
end Critical.Shield.Method.Vary
