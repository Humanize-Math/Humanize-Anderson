import Critical.TangentDuoPlateOrders
import Critical.TangentDuoTurnFinal
import Critical.SpatialRestartOrbitTerminalDriver

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTurnOrderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- At each terminal step the registered probes and the Gaussian response
patterns suffice for all three terms of the return identity. -/
theorem SensorSetup.spin_stage {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hgrad : GradientPlates W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ D₀ : ℝ, 0 < θ → θ ≤ 1/5000000000 → 1 ≤ D₀ →
    ∀ᶠ N in atTop, ∀ {A M σ u₀ r v f d₀ : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      ∀ i < p.grid.part.count, (∀ k ≤ i, p.terminalRows.D k Y ≤ N^(1/50:ℝ)*σ) →
        p.SpinChecks i Y (b r).2.1 (duoScale N σ) (256*(1+|D₀|)) ∧
          p.SpinPatterns i (b r).2.1 →
        p.ReturnBounds i Y (b r).2.1 (duoScale N σ) := by
  filter_upwards [h.suffix_entry hcover hsc hB family hnorm hT hh hδ hβ hg hd,
    h.suffix_turn hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad,
    spin_driver W φ m hB family h.base h.full h.half hsc hT hh hδ hβ hg]
    with R hr hr₁ hr₂
  filter_upwards [hr,hr₁,hr₂,eventually_ge_atTop (0:ℝ)] with J hj hj₁ hj₂ hJ
  intro θ D₀ hθ hθ' hD₀
  obtain ⟨T,hT'⟩ := eventually_atTop.1 ((Tangent.Radii.regime (show (0:ℝ) ≤ 1 by norm_num)
    hθ (by linarith only [hθ'])).and
    (((Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop (1:ℝ))).and
      (Tangent.Origin.grows.eventually (eventually_ge_atTop (65:ℝ)))))
  filter_upwards [hj θ hθ hθ',hj₁ θ hθ hθ',hj₂ θ D₀ hθ hθ' hD₀,suffix_registered W φ m B hnorm hh hJ hθ hθ' D₀,
      eventually_ge_atTop T,eventually_ge_atTop |D₀|]
    with N hp hp₁ hp₂ ht hN hD
  intro A M σ u₀ r v f d₀ s b L d p hsig hline hpath hi hx fr hs hL hmass hsl e Y i hi' hbound htest
  have hg' := (hpath.scalar hi hx fr d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans (coupling_band d.fit hx).2
  have hrun : Through (s.sample (b r)) P (-β*A) (2*R) := by
    intro k hk t ht₀ _
    linarith only [hi.bound k hk t ht₀,abs_nonneg (heightAt (s.sample (b r)) P k t)]
  obtain ⟨hh₀,hh₁,hh₂⟩ := hT' A (hN.trans d.fit.low)
  have hy := plate_grow hJ hx
  refine ht d p hg' hq (L:=L) (v:=v) hs hmass hL hsl i hi' htest.1 ?_
    (hp d p (hD.trans d.fit.low) hsig hline hy hh₀
      hg' hq hrun (L:=L) (v:=v) hs hmass hL hsl i hi' hbound)
  intro hne
  refine hp₁ d p (hD.trans d.fit.low) hsig hline hy hg' hq hrun (L:=L) (v:=v) hs hmass hL hsl i hi' hbound hne ?_
  have hD₁ := hbound i le_rfl
  have hpay := turn_scale_price d.fit.positive.le hs.le
  exact p.turn_from_rates hi' hh₁ (by linarith only [hθ']) hh₂
    ((mul_nonneg (Real.rpow_nonneg (zero_le_one.trans d.fit.positive.le) _) hs.le).trans hpay) (hD₁.trans hpay)
    (hp₂ d p hy hg' hq hrun (L:=L) (v:=v) hs hmass hL hsl i hi' hD₁ htest.1 htest.2 hne)

theorem SensorSetup.spin_step {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hgrad : GradientPlates W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ D₀ : ℝ, 0 < θ → θ ≤ 1/5000000000 → 1 ≤ D₀ →
    ∀ᶠ N in atTop, ∀ {A M σ u₀ r v f d₀ : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      (∀ k ≤ p.grid.part.count, p.terminalRows.D k Y ≤ N^(1/50:ℝ)*σ) →
      (∀ i < p.grid.part.count, p.SpinChecks i Y (b r).2.1 (duoScale N σ) (256*(1+|D₀|)) ∧
          p.SpinPatterns i (b r).2.1) →
      ∀ i < p.grid.part.count, p.ReturnBounds i Y (b r).2.1 (duoScale N σ) := by
  filter_upwards [h.spin_stage hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad] with R hr
  filter_upwards [hr] with J hj
  intro θ D₀ hθ hθ' hD₀
  filter_upwards [hj θ D₀ hθ hθ' hD₀] with N hp
  intro A M σ u₀ r v f d₀ s b L d p hsig hline hpath hi hx fr hs hL hmass hsl e Y hbound htest i hi'
  exact hp d p hsig hline hpath hi hx fr (v:=v) (L:=L) hs hL hmass hsl i hi'
    (fun k hk => hbound k (hk.trans hi'.le)) (htest i hi')

/-- Starting with the two scalar rows and the measured path, propagate
the terminal estimate by induction without assuming it at later points. -/
theorem SensorSetup.spin_induction {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hgrad : GradientPlates W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ D₀ : ℝ, 0 < θ → θ ≤ 1/5000000000 → 1 ≤ D₀ →
    ∀ ε : ℝ, 16*θ ≤ ε → ε ≤ 1/50 →
    ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ β/32 →
    ∀ C₀ K₀ H : ℝ, 0 ≤ C₀ →
    ∀ᶠ N in atTop, ∀ {A M σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N σ f d₀ →
      d.ActualRows p e σ C₀ K₀ H →
      (∀ i < p.grid.part.count, (∀ k ≤ i, p.terminalRows.D k Y ≤ N^(1/50:ℝ)*σ) →
        p.SpinChecks i Y (b r).2.1 (duoScale N σ) (256*(1+|D₀|)) ∧
          p.SpinPatterns i (b r).2.1) →
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ N^ε*σ/2) ∧
        ∀ i < p.grid.part.count, p.ReturnBounds i Y (b r).2.1 (duoScale N σ) := by
  filter_upwards [h.spin_stage hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad] with R hr
  filter_upwards [hr,eventually_ge_atTop (0:ℝ)] with J hj hJ
  intro θ D₀ hθ hθ' hD₀ ε hε hε' C f d₀ hC hc₀ hpf hfc C₀ K₀ H hC₀
  have hu : θ ≤ 1/5000 := by linarith only [hθ']
  have htu : 8*f < 3*β/4 := by linarith only [hfc,q.beta]
  obtain ⟨T,hT'⟩ := eventually_atTop.1
    (warm_switch_laws W φ m B d₀ (by linarith only [hβ] : β ≤ 1)
      family.profiles hpf htu)
  filter_upwards [hj θ D₀ hθ hθ' hD₀,eventually_ge_atTop T,
    pair_thresholds hC hθ hu q.beta C₀ K₀ H J R,
    tail_prefix W φ m B J hβ hJ (by linarith only [hε,hθ] : 0 < ε) hθ hε hε' C C₀ K₀ H hC hc₀ hC₀]
    with N hp hN hthr ht
  intro A M σ u₀ r v s b L d p hsig hline hpath hi hx fr hs hL hmass hsl e Y hprob hrow htest
  exact ht d p hpath (hthr A d.fit.low) hi hx fr (l:=v) (L:=L) hs hL hmass hsl
    (hT' A (hN.trans d.fit.low)) hprob hrow (fun i hi' hbound =>
    hp d p hsig hline hpath hi hx fr (v:=v) (L:=L) hs hL hmass hsl i hi' hbound
      (htest i hi' hbound))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
