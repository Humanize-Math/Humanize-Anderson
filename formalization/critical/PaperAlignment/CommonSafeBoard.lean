import Critical.TransitArcScalarReadoutPath
import PaperAlignment.CommonSafeRoute
import Critical.TransitArcScalarClean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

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

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M

variable {U : ℝ} {hb : β ≤ 1/100000000}



open Cubic.Feed (endPrice traceBudget)

theorem ScalarWindow.safe_responses (w : ScalarWindow W φ m B J R f d₀ C N M hb)
    (hstart : ScalarStart W φ m B J N)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r)
    (hterm : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ))
    (hkin : ‖kinetic (b r)‖ ≤ Meter.radius) (hsmall : ‖kinetic (b r)‖ ≤ 1/H₀^50)
    (hfix : Meter.Trace.SafeFixedWindow N)
    (hprice : Cubic.Feed.endPrice (tailPrice C U R) 2000000 ≤ H₀)
    (hz : AllModes W φ m B J R N) (hU : 0 ≤ U) (hp : PairModes W φ m B J R N U)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (ht : fr.around.self_of_nhds.TraceBound (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ (endPrice (traceBudget C R U) 2)) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let e := arcDirection b r l (σ • L)
    h.RotatingRemainders e L t (-(2*β)*M) N σ (scalarFactor C R U) 106 ∧
    h.LateResponse e t N σ (responsePrice C R U) := by
  have hk := scalarFactor_large C R U
  have hy : -M/100 ≤ -(2*β)*M := by
    linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos]
  have q₀ : g.Shot (-(2*β)*M) := g.strip_shot (by linarith only [hy,g.pos])
    (by linarith only [mul_pos q.beta g.pos])
  exact w.safe_solve p hi hx fr hs hL hl hm hterm hkin hsmall hfix hprice hz hU hp hk q₀ le_rfl hy d
    hstart (ht.increase hs.le (le_max_right _ _))

theorem ScalarControl.safe_read (w : ScalarControl W φ m B J R f d₀ C U N M hb)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r)
    (hterm : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ))
    (hsmall : ‖kinetic (b r)‖ ≤ 1/H₀^50)
    (hfix : Meter.Trace.SafeFixedWindow N)
    (hprice : Cubic.Feed.endPrice (tailPrice C U R) 2000000 ≤ H₀)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let e := arcDirection b r l (σ • L)
    h.TraceBound e t N σ (scalarFactor C R U) ∧
    h.RotatingRemainders e L t (-(2*β)*M) N σ (scalarFactor C R U) 106 ∧
    h.EndRates e t N σ (endCharge C R U) := by
  obtain ⟨hrate,ht⟩ := w.window.rates p hi hx fr hs hL hl hm hterm
    w.whole w.angle w.positive w.pairs w.disc w.spacing d
  obtain ⟨he,hz⟩ := w.window.safe_responses w.start p hi hx fr hs hL hl hm hterm (w.small hx)
    hsmall hfix hprice w.modes w.positive w.pairs d ht
  have hk := Cubic.Feed.traceBudget_nonneg w.window.cost w.window.nonnegative w.positive
  refine ⟨ht.increase hs.le (le_max_right _ _),he,
    hrate.combine hk (le_max_left _ _) p hb w.window.regular hs.le ?_⟩
  intro j hj y hy hyt
  refine (hz j hj y hy hyt).trans ?_
  unfold Cubic.Feed.endSlope
  have hn := zero_lt_one.trans p.positive
  have hc : responsePrice C R U ≤ endCharge C R U := le_max_right _ _
  gcongr

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

open Cubic.Feed (endPrice traceBudget)

theorem SensorSetup.safe_path_under_rows {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ U : ℝ, 0 ≤ U ∧
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ C₀ ξ H δ : ℝ, 0 ≤ C₀ → Meter.LeadingBounds ξ →
      Meter.LeadingBounds H → 2*ξ ≤ β*H → 0 ≤ δ → δ < 1/200 →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      ‖kinetic (b r)‖ ≤ 1/Tangent.Origin.root N^50 →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let r₀ := Tangent.Radii.radius N A θ 0
      let X := readingVelocity r₀ (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      let S := N^(1/50:ℝ)
      let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
      let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
      s.TerminalControl (b r) e (C₀*σ) →
      (∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        d.ActualRows p e a C₀ (endCharge C₀ R U) H → d.Fluctuations p e a) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ ∧
      Cubic.Feed.Scalar.RotatingSize N H (scalarFactor C₀ R U) 106 ∧
      d.room.self_of_nhds.TraceBound e r₀ N σ (scalarFactor C₀ R U) ∧
      d.room.self_of_nhds.EndRates e r₀ N σ (endCharge C₀ R U) ∧
      ∀ y ∈ Icc (-A/100) (-(2*β)*A),
        d.room.self_of_nhds.RotatingRemainders e L r₀ y N σ (scalarFactor C₀ R U) 106 := by
  obtain ⟨c,hc,hc',hf⟩ := h.path_under_spun_fluctuations hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with R hf hR
  filter_upwards [hf,scalar_controls W φ m family hB hT hβ hR] with J hf hw
  obtain ⟨U,hU,hw⟩ := hw
  refine ⟨U,hU,?_⟩
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hc₀ hpf hfc hfd C₀ ξ H δ hC₀ hξ hH hξH hδ₀ hd'
  have hK := endCharge_nonneg hC₀ hR hU
  filter_upwards [hf C f d₀ hC hc₀ hpf hfc hfd C₀ _ ξ H δ hC₀ hK hξ hH hξH hδ₀ hd',
      hw C₀ hC₀ f hpf (hfc.trans hc') d₀ (by linarith only [hF,hfd]),
      Meter.Trace.safe_fixed_windows,
      Tangent.Origin.grows.eventually (eventually_ge_atTop (endPrice (Room.tailPrice C₀ U R) 2000000)),
      Cubic.Feed.Scalar.RotatingSize.eventually H (scalarFactor_large C₀ R U)
        (by norm_num : (0:ℝ) ≤ 106)] with N hf hw hfix hprice hsize
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hpath hi hx hsmall fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  have w := hw A d.fit.low hpath
  have hprob := hf d p hsig hline hD₀ hpath hi hx fr (v:=v) (L:=L) hs hL hmass hsl hpay
  have hready : d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ := by
    apply hprob
    intro a ha hearly hlate hprobes hL' hm' hl'
    have hrow := hsteps a ha hearly hlate hprobes hL' hm' hl'
    have he := (enlarged_direction hs ha.le hmass hL hsl).2.2.2
    have hc := hpay.mono (mul_le_mul_of_nonneg_left ha.le hC₀)
    have hread := w.safe_read d.fit hi hx fr (hs.trans ha) hL' hl' hm'
    rw [he] at hread
    obtain ⟨_,hr,ht⟩ := hread hc hsmall hfix hprice hprobes
    exact ⟨⟨_,_,hsize,hr⟩,ht,hrow⟩
  obtain ⟨hprobe,hearly,hlate⟩ := hready
  obtain ⟨ht,hr,hend⟩ := w.safe_read d.fit hi hx fr hs hL hsl hmass hpay hsmall hfix hprice hprobe
  refine ⟨hprobe,hearly,hlate,hsize,ht,hend,?_⟩
  intro y hy n hn z hz hu
  have q₀ : s.Shot (-(2*β)*A) := s.strip_shot (by linarith only [hy.1,hy.2,s.pos])
    (by linarith only [mul_pos q.beta s.pos])
  exact hr n ⟨hn.1,hn.2.trans (s.grid.first_le (hy.2.trans q₀.arc.2))⟩ z hz ⟨hu.1,hu.2.trans hy.2⟩


theorem SensorSetup.safe_scalar_path {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ U : ℝ, 0 ≤ U ∧
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C₀ ≥ (0:ℝ), ∀ᶠ H in atTop,
    ∀ f d₀ : ℝ, 0 < f → f ≤ c → F ≤ d₀ →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      ‖kinetic (b r)‖ ≤ 1/Tangent.Origin.root N^50 →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let r₀ := Tangent.Radii.radius N A θ 0
      let X := readingVelocity r₀ (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      let S := N^(1/50:ℝ)
      let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
      let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
      s.TerminalControl (b r) e (C₀*σ) →
      (PathInputs W φ m B J R f d₀ N A hβ → ∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        d.ActualRows p e a C₀ (endCharge C₀ R U) H → d.Fluctuations p e a) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ ∧
      Cubic.Feed.Scalar.RotatingSize N H (scalarFactor C₀ R U) 106 ∧
      d.room.self_of_nhds.TraceBound e r₀ N σ (scalarFactor C₀ R U) ∧
      d.room.self_of_nhds.EndRates e r₀ N σ (endCharge C₀ R U) ∧
      ∀ y ∈ Icc (-A/100) (-(2*β)*A),
        d.room.self_of_nhds.RotatingRemainders e L r₀ y N σ (scalarFactor C₀ R U) 106 := by
  obtain ⟨c,hc,hc',hf⟩ := h.safe_path_under_rows hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with R hf hR
  filter_upwards [hf,path_inputs W φ m family hB hT hβ hR] with J hf hw
  obtain ⟨U,hU,hf⟩ := hf
  refine ⟨U,hU,?_⟩
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C₀ hC₀
  obtain ⟨ξ,hξ⟩ := Meter.leading_bounds.exists
  filter_upwards [Meter.leading_bounds,eventually_ge_atTop (2*ξ/β)] with H hH hξH
  have hh : 2*ξ ≤ β*H := by rw [mul_comm β H]; exact (div_le_iff₀ q.beta).mp hξH
  intro f d₀ hpf hfc hfd
  let C := max 1 Reading.charge
  filter_upwards [hf C f d₀ (le_max_left _ _) (le_max_right _ _) hpf hfc hfd
    C₀ ξ H 0 hC₀ hξ hH hh le_rfl (by norm_num),
    hw f hpf (hfc.trans hc') d₀ (by linarith only [hF,hfd])] with N hf hw
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hi hx hsmall fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  have hh₀ := hw A d.fit.low
  exact hf d p hsig hline hD₀ hh₀ hi hx hsmall fr (v:=v) (L:=L) hs hL hmass hsl hpay
    (hsteps hh₀)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
