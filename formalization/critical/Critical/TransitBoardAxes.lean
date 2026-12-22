import Critical.TransitArcScalarBoard
import Critical.TangentDuoRotating

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardSpunFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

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

namespace FlatBoard

open Cubic.Feed.Scalar (markPrice)
open Room Board
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ U : ℝ}

theorem spinning_axes {home : g.Room (-M,b r,0)}
    (p : FlatBoard home θ D₀) (hfit : Fit N M θ) (hb : β ≤ 1/100000000)
    (h : PathInputs W φ m B J R f d₀ N M hb) (t : PairThresholds C C₀ (endCharge C₀ R U) H J R β N M θ)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (hsmall : ‖kinetic (b r)‖ ≤ Tangent.Origin.root N/N)
    (w : ScalarControl W φ m B J R f d₀ C₀ U N M hb)
    (hsize : Cubic.Feed.Scalar.RotatingSize N H (scalarFactor C₀ R U) 106)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hmass : cellMassSpeed M N J σ b r)
    (hsl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hJ : 0 ≤ J) (hR : 0 ≤ R) (hf : 0 < f)
    (hC₀ : 0 ≤ C₀) (hd₀ : 0 ≤ δ) (hd : δ < 1/200)
    (hK : Meter.LeadingBounds K) (hH : Meter.LeadingBounds H) (hKH : 2*K ≤ β*H)
    (hpay : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C₀*σ))
    (hprob : home.PathProbes (arcDirection b r l (σ • L)) (r₀) N σ f d₀)
    : let Y := readingVelocity (s₀) (b r).2.1 (arcDirection b r l (σ • L))
      (∀ i ≤ p.grid.part.count, ‖p.terminalRows.z i Y‖ ≤ endPrice (endCharge C₀ R U) 2*σ) ∧
        (∀ i < p.grid.part.count, |p.terminalRows.b i Y/σ| ≤ endPrice (endCharge C₀ R U) (markPrice H)/N) := by
  intro Y
  have hK₀ := endCharge_nonneg hC₀ hR w.positive
  have hkin := w.small hx
  have hband := coupling_band hfit hx
  obtain ⟨_,herr,hend⟩ := w.read hfit hi hx fr hs hL hsl hmass hpay hsmall hprob
  let e := arcDirection b r l (σ • L)
  let h₀ := home
  have hc := hpay.mono (mul_le_mul_of_nonneg_right t.cost hs.le)
  have hg₀ := (h.scalar hi hx fr hfit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,hfit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed hfit hmass hs hL hsl (t.mass.trans he') (t.large.trans he')
  have hU : 0 ≤ markPrice H := by
    have := zero_lt_one.trans_le hH.1
    unfold Cubic.Feed.Scalar.markPrice Cubic.Feed.Scalar.startPrice
    positivity
  have hky : ∀ {y : ℝ} (q₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ -(2*β)*M →
      ‖q₀.kineticRow h₀ p.room (r₀) (readingVelocity (r₀) (b r).2.1 e)‖ ≤ 2*σ := by
    intro y q₀ hy₀ hy
    exact (hprob.axis_row (hu:=hb) hfit h.back hi hx fr q₀ hy hs hL hmass hsl t.mass t.large
      h.origin h.moving t.wide t.left h.masses hy₀ (by nlinarith only [q.beta,g.pos,hy]) hJ hd t.speed
      h.ordinary t.right hR t.height hc h.reflected hd₀ h.evidence h.fold h.angle t.regular h.turn
      h.law hf).kinetic_small (hfit.pos (Nat.zero_le _)) hL hs.le
      (Real.rpow_le_one_of_one_le_of_nonpos hfit.positive.le (by linarith only [hd₀]))
  have hvy : ∀ {y : ℝ} (q₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ -(2*β)*M →
      |q₀.varianceRow h₀ p.room (r₀) (readingVelocity (r₀) (b r).2.1 e)/σ| ≤ markPrice H/N :=
    hprob.rotating_marked_until hfit t.regular hb hi hx hs hL hmass hsl t.mass t.large
    t.wide h.turn h.law fr hf t.left t.right h.evidence h.moving hR t.height hc h.back h.scalar hkin
    hband hK hH hKH t.scalar t.regularity t.small hsize herr
  obtain ⟨hlz,hlb⟩ := p.full_rows hfit hb hK₀ hU hprob hi hx hs t.regular t.wide h.turn h.law
    fr hf hg' hsp t.left h.moving h.back hend hky hvy
  exact ⟨hlz,hlb⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
