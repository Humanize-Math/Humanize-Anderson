import Critical.TangentDuoCrudeLimit
import Critical.TangentDuoSpinOffer
import Critical.TangentDuoSpinPointed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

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


open Cubic.Feed (duoScale)


/-- The discrete terminal induction after accounting for the measured gradient
columns, calibration, conditional clipping, and the change in cell radius. -/
theorem SensorSetup.spin_sampled {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hmv : MovingProbes m)
    (hgrad : GradientPlates W φ m B K) (hpat : Room.TerminalPatterns W φ m B K)
    (hker : Room.TerminalKernel W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 → ∀ᶠ D₀ in atTop,
    ∀ ε : ℝ, 16*θ ≤ ε → ε ≤ 1/50 →
    ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ β/32 →
    ∀ C₀ K₀ H : ℝ, 0 ≤ C₀ →
    ∀ᶠ N in atTop, ∀ {A M σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      p.good = d.room.self_of_nhds.safe (s.grid.firstFace (-β*A)) →
      d.room.self_of_nhds.FrozenMatch → d.DecisionSignals → d.SensorLine →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      (forward (Tangent.Radii.radius A A θ 0) (b r).2.1 Y = 0 ∨
        σ ≤ readingLimit A * ‖forward (Tangent.Radii.radius A A θ 0) (b r).2.1 Y‖) →
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N σ f d₀ →
      d.ActualRows p e σ C₀ K₀ H →
      (∀ i, ∀ hi : i < p.grid.part.count, (∀ k ≤ i, p.terminalRows.D k Y ≤ N^(1/50:ℝ)*σ) →
        p.SpinSheet hi Y (b r).2.1 (duoScale N σ) ∧ p.SpinNear hi Y (duoScale N σ)) →
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ N^ε*σ/2) ∧
        ∀ i < p.grid.part.count, p.ReturnBounds i Y (b r).2.1 (duoScale N σ) := by
  filter_upwards [h.spin_pointed hcover hsc hB family hnorm hT hh hδ hβ hg hd hmv hgrad hpat,
    h.spin_offer hcover hsc hB family hnorm hT hh hδ hβ hmv hg hd hpat hker] with R ht hp
  filter_upwards [ht,hp,eventually_ge_atTop (0:ℝ)] with J ht hp hJ
  intro θ hθ hθ'
  filter_upwards [hp θ hθ hθ',ht θ hθ hθ'] with D₀ hp ht
  intro ε hε hε' C f d₀ hC hc₀ hpf hfc C₀ K₀ H hC₀
  filter_upwards [ht ε hε hε' C f d₀ hC hc₀ hpf hfc C₀ K₀ H hC₀,hp,eventually_ge_atTop (64:ℝ)]
    with N ht hp hN A M σ u₀ r v s b L d p hme hfr hsig hline hpath hi hx fr hs hL hmass hsl e Y hscaled hprob hrow htest
  have he : p.MeasuredEnd := by
    refine ⟨Set.univ,by rw [hme,Set.inter_univ],?_⟩
    simp only [Set.compl_univ,measureReal_empty]
    exact (Real.exp_pos _).le
  refine ht d p hme hfr hsig hline hpath hi hx fr (v:=v) (L:=L) hs hL hmass hsl hscaled hprob hrow ?_
  have hg' := (hpath.scalar hi hx fr d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans (coupling_band d.fit hx).2
  have hrun : Through (s.sample (b r)) P (-β*A) (2*R) := by
    intro k hk t ht₀ _
    linarith only [hi.bound k hk t ht₀,abs_nonneg (heightAt (s.sample (b r)) P k t)]
  have hw : (b r).2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg (b r).2.1)]
  have hga : 1 ≤ (b r).2.1*A := by
    have hc := (coupling_band d.fit hx).1
    have hc' := mul_le_mul_of_nonneg_left (show (b r).2.1^2 ≤ (b r).2.1 by nlinarith only [mul_le_mul_of_nonneg_left hw hg'.le])
      (show 0 ≤ N by linarith only [hN])
    linarith only [hc,hc',mul_le_mul_of_nonneg_left d.fit.low hg'.le]
  intro i hi' hdi
  obtain ⟨hb,hc⟩ := htest i hi' hdi
  exact ⟨hp d p he (plate_grow hJ hx) hg' hga hq hrun (L:=L) (v:=v) hs hmass hL hsl i hi'
    (hdi i le_rfl) hc hb,hc⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
