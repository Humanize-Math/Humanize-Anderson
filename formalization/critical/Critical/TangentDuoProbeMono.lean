import Critical.TransitArcTurnRun
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoProbeMonoInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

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


open Cubic.Warm
variable {h}

theorem PathProbes.mono {s₀ σ' : ℝ} (p₀ : h.PathProbes e s₀ N σ f d₀)
    (hn : 0 < N) (hs : σ ≤ σ') : h.PathProbes e s₀ N σ' f d₀ := by
  constructor
  · intro j hj hj' y hy hy'
    obtain ⟨Γ,I,hΓ,n,d,c,hwin⟩ := p₀.1 j hj hj' hy hy'
    refine ⟨Γ,I,hΓ,n,d,c,fun p => ?_⟩
    have hu := Alarm.Mass.pos y
    have hc : Cubic.Warm.reach N * Cubic.Feed.duoScale N σ / radiusTime y^3 ≤
        Cubic.Warm.reach N * Cubic.Feed.duoScale N σ' / radiusTime y^3 := by
      unfold Cubic.Warm.reach Cubic.Feed.duoScale Tangent.Origin.root
      gcongr
    have he (R : ℝ) := mul_le_mul_of_nonneg_right hc (by
      unfold Cubic.Warm.loss; positivity : 0 ≤ Cubic.Warm.loss N f d₀ (radiusTime y) R)
    have hw' := hwin p
    refine ⟨hw'.entry.mono (by linarith only [hc]),
      fun R hr hR => (hw'.long R hr hR).mono (he R),?_⟩
    intro R hr
    obtain ⟨Y,hy₁,hY,hb⟩ := hw'.keep R hr
    exact ⟨Y,hy₁,hY,hb.mono (he R)⟩
  intro j hj hj'
  obtain ⟨Γ,I,hΓ,n,d,c,hoff,hc,hwin⟩ := p₀.2 j hj hj'
  have hu := Alarm.Mass.pos (g.grid.logPoint (j+1))
  have he : σ * Real.exp (f*M) / radiusTime (g.grid.logPoint (j+1))^3 ≤
      σ' * Real.exp (f*M) / radiusTime (g.grid.logPoint (j+1))^3 := by gcongr
  exact ⟨Γ,I,hΓ,n,d,c,hoff,hc.trans (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le),
    fun p => (hwin.before p).mono he,fun p => (hwin.after p).mono he⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

