import PaperAlignment.UniformBudget
import PaperAlignment.UniformCarry
import PaperAlignment.UniformSeed
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformJoinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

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

namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ K₀ : ℝ}

open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal

theorem join_constant {V Q : ℝ} (d : Board g (-M,b r,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀)
    (h : PathInputs W φ m B J R f d₀ N M d.small) (t : PairThresholds C C₀ K₀ H J R β N M θ)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hmass : cellMassSpeed M N J σ b r)
    (hsl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hR : 0 ≤ R) (hC : 0 ≤ C₀)
    (hpay : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C₀*σ))
    (hprob : d.room.self_of_nhds.PathProbes (arcDirection b r l (σ • L)) (r₀) N σ f d₀)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/5000)
    (hC' : 1 ≤ C) (w : UniformBudget C₀ K₀ (1+2*q.setup.loss.K) V Q)
    (v : d.ActualRows p (arcDirection b r l (σ • L)) σ C₀ K₀ H)
    (hpair : d.PairedSamples p (arcDirection b r l (σ • L)) σ)
    (hw : RouteBalance N θ (endPrice K₀ (markPrice H)))
    (hgain : 32*endPrice K₀ (markPrice H)*N^(1/50:ℝ) ≤ Real.sqrt N)
    (hl : WarmSwitchLaw W φ m B f d₀ M) :
    let Y := readingVelocity (s₀) (b r).2.1 (arcDirection b r l (σ • L))
    p.terminalRows.D 0 Y ≤ V*σ → p.terminalRows.F 0 Y ≤ V*σ →
    ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ Q*σ := by
  have hband := coupling_band d.fit hx
  have hg₀ := (h.scalar hi hx fr d.fit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed d.fit hmass hs hL hsl (t.mass.trans he') (t.large.trans he')

  have hq' := (d.room.self_of_nhds.plate_strength (plate_at_base hx) d.fit).2.1
  have hge : d.room.self_of_nhds.data.g = (b r).2.1 :=
    (values d.room.self_of_nhds.pos (b r) d.room.self_of_nhds.inside).2.1
  rw [hge,le_div_iff₀ g.pos] at hq'
  intro Y hD hF
  have hc := uniform_carry d p h t hi hx fr hs hL hmass hsl hR hC hpay hprob hθ hθ'
  refine constant_depth d p t hC' w v hpair hC hs hg₀ hband.1 hq' hθ hθ' hw hgain hD hF hc ?_
  intro i _
  have h₁ := hprob.fourth d.room d.fit t.regular hi hx fr h.evidence hs h.moving t.wide
    hl hg' hsp (p.grid.fit.pos (Nat.zero_le _)) (g.flat_shot p.grid i) (g.flat_shot p.grid (i+1))
    ((p.grid.first_after d.fit).trans (p.grid.ordered (Nat.zero_le _)))
    (p.grid.ordered (Nat.le_succ i)) (p.grid.interval (i+1)).2
  exact h₁.weaken (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w.thermal hs.le) (sq_nonneg _))

end Board
end Gauge
end Critical.Shield.Method.Vary
