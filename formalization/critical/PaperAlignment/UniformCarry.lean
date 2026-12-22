import PaperAlignment.UniformMass
import Critical.TangentDuoPosted
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformCarryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem radius_change {N A θ r s : ℝ} (hn : 2 ≤ N) (ha : N ≤ A)
    (hu : A ≤ 2*N) (ht : 0 ≤ θ) (ht' : θ ≤ 1/5000)
    (hr : 0 < r) (hs : 0 < s) (h : r/s ≤ (A^θ)^2) :
    r^2 ≤ root N * s^2 := by
  have hn' : 1 ≤ N := by linarith only [hn]
  have hp := zero_le_one.trans hn'
  have ha' := hp.trans ha
  have hc : A ≤ N^2 := by nlinarith only [hu,mul_le_mul_of_nonneg_right hn hp]
  rw [← div_le_iff₀ (sq_pos_of_pos hs),← div_pow]
  refine (pow_le_pow_left₀ (div_pos hr hs).le h 2).trans ?_
  refine (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀
    (Real.rpow_nonneg ha' θ) (Real.rpow_le_rpow ha' hc ht) 2) 2).trans ?_
  rw [← pow_mul,← Real.rpow_mul_natCast (sq_nonneg _),← Real.rpow_natCast_mul hp]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by push_cast; linarith only [ht'] :
      (↑(2:ℕ) : ℝ)*(θ*↑(2*2:ℕ)) ≤ 1/100)

theorem uniform_carry (d : Board g (-M,b r,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀)
    (h : PathInputs W φ m B J R f d₀ N M d.small) (t : PairThresholds C C₀ K₀ H J R β N M θ)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hmass : cellMassSpeed M N J σ b r)
    (hsl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hR : 0 ≤ R) (hC : 0 ≤ C₀)
    (hpay : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C₀*σ))
    (hprob : d.room.self_of_nhds.PathProbes (arcDirection b r l (σ • L)) (r₀) N σ f d₀)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/5000) :
    let Y := readingVelocity (s₀) (b r).2.1 (arcDirection b r l (σ • L))
    ∀ i < p.grid.part.count,
      |Real.exp (p.grid.atTime (i+1))^2*p.terminalSignal i Y 0| ≤ 32*(1+C₀)*σ := by
  have hband := coupling_band d.fit hx
  have hg₀ := (h.scalar hi hx fr d.fit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed d.fit hmass hs hL hsl (t.mass.trans he') (t.large.trans he')

  intro Y i hi₀
  let z := g.flat_shot p.grid i
  let q₁ := g.strip_shot (show -M ≤ -β*M by
    linarith only [g.pos,mul_le_mul_of_nonneg_right d.small g.pos.le]) le_rfl
  have hq := radius_change t.largeN d.fit.low d.fit.high hθ hθ'
    (Real.exp_pos (p.grid.atTime (i+1))) (Real.exp_pos (p.grid.atTime i))
    (p.grid.bounds t.last hi₀).2.2
  have hmu := hprob.scaled_mass d.room d.fit t.regular d.small hi hx h.evidence hs h.moving
    t.wide hR t.height hC hpay q₁ h.back fr hg' hsp z
    ((p.grid.first_after d.fit).trans (p.grid.ordered (Nat.zero_le _))) (p.grid.interval i).2
    _ (p.grid.interval (i+1)).2 hq
  let h₀ := d.room.self_of_nhds
  dsimp only at hmu
  rw [← h₀.signal_row d.room z,h₀.signal_physical d.room z (d.fit.pos (Nat.zero_le _)),
    ← h₀.signal_physical d.room z (p.grid.fit.pos (Nat.zero_le _)),h₀.signal_row d.room z] at hmu
  change _ * |p.terminalRows.m i Y| ≤ _ at hmu
  rw [p.terminal_signal_mass,abs_mul,abs_of_pos (sq_pos_of_pos (Real.exp_pos _))] at hmu
  rw [abs_mul,abs_of_pos (sq_pos_of_pos (Real.exp_pos _))]
  apply le_of_mul_le_mul_left _ (Alarm.Mass.pos (p.grid.atTime i))
  rw [mul_left_comm] at hmu
  exact hmu

end Board
end Gauge
end Critical.Shield.Method.Vary
