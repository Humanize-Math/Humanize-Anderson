import Critical.SpatialRestartOrbitFrostWindows
import Critical.TransitArcScalarBoard
import Critical.TangentDuoFineTerminal
import Critical.TangentDuoRouteResult
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostClaimPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1570000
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

theorem SensorSetup.frost_path {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ U : ℝ, 0 ≤ U ∧
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 → 16*θ ≤ ε →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ C₀ ξ H : ℝ, 0 ≤ C₀ → Meter.LeadingBounds ξ →
      Meter.LeadingBounds H → 2*ξ ≤ β*H →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      ‖kinetic (b r)‖ ≤ Tangent.Origin.root N/N → ‖kinetic (b r)‖ ≤ Meter.radius →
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
      (∀ a ≥ σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        d.ActualRows p e a C₀ (endCharge C₀ R U) H → d.ReturnedSamples p e a) →
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ N^ε*σ/2) ∧
      ∀ y ∈ Icc (-A/100) (-(2*β)*A),
        d.room.self_of_nhds.RotatingArc e L y N σ f d₀ (scalarFactor C₀ R U) 106 := by
  obtain ⟨c,hc,hc',hf⟩ := h.path_under_rows hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  have hw := h.fluctuate hcover hsc hB family hnorm hT hh hδ hβ hg hd
  filter_upwards [hf,hw,eventually_ge_atTop (0:ℝ)] with R hf hw hR
  filter_upwards [hf,hw,eventually_ge_atTop (0:ℝ)] with J hf hw hJ
  obtain ⟨U,hU,hf⟩ := hf
  refine ⟨U,hU,?_⟩
  intro θ M hθ hθ' hu
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hc₀ hpf hfc hfd C₀ ξ H hC₀ hξ hH hξH
  let K₀ := endCharge C₀ R U
  have hK₀ : 0 ≤ K₀ := endCharge_nonneg hC₀ hR hU
  have hu' : θ ≤ 1/5000 := by linarith only [hθ']
  have htu : 8*f < 3*β/4 := by linarith only [hfc,hc',q.beta]
  obtain ⟨T,hT'⟩ := eventually_atTop.1
    (warm_switch_laws W φ m B d₀ (by linarith only [hβ] : β ≤ 1)
      family.profiles hpf htu)
  filter_upwards [hf C f d₀ hC hc₀ hpf hfc hfd C₀ ξ H 0 hC₀ hξ hH hξH le_rfl (by norm_num),
    hw θ M hθ hθ' C f d₀ hC hc₀ hpf (hfc.trans hc') C₀ K₀ H hC₀,
    tail_fine W φ m B J hβ hJ hε hθ hu C C₀ K₀ H hC hc₀ hC₀,
    pair_thresholds hC hθ hu' q.beta C₀ K₀ H J R,eventually_ge_atTop T]
    with N hf hw ht hthr hN
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hpath hi hx hsmall hhkin fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  have hthr₀ := hthr A d.fit.low
  have hswitch : WarmSwitchLaw W φ m B f d₀ A := hT' A (hN.trans d.fit.low)
  obtain ⟨hprob,hearly,hlate,hsize,_,hend,hrest⟩ :=
    hf d p hsig hline hD₀ hpath hi hx hsmall fr (v:=v) (L:=L) hs hL hmass hsl hpay
      (by
        intro a ha hearly hlate hprob hL' hm' hl' hrow
        have hret := hsteps a ha.le hearly hlate hprob hL' hm' hl' hrow
        have he := (enlarged_direction hs ha.le hmass hL hsl).2.2.2
        have hfl := hw d p hsig hline hpath hi hx fr (v:=v) (L:=((σ/a) • L))
          (hs.trans ha) hL' hm' hl'
        rw [he] at hfl
        exact hfl hearly hlate hprob hrow hret)
  have he : -(2*β)*A ∈ Icc (-A/100) (-(2*β)*A) :=
    ⟨by linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le],le_rfl⟩
  have hband := coupling_band d.fit hx
  have hrow := d.spun_rows p hpath hthr₀ hi hx fr hhkin hband hs hL hmass hsl hJ hR hpf
    hC₀ hK₀ (le_refl 0) (by norm_num) hξ hH hξH hpay hprob ⟨_,_,hsize,hrest _ he⟩ hend
  have hret := hsteps σ le_rfl hearly hlate hprob
    (by rw [div_self hs.ne',one_smul];exact hL) hmass hsl hrow
  exact ⟨ht d p hpath hthr₀ hi hx fr hs hL hmass hsl hswitch hprob hrow hret.tail,
    fun y hy => ⟨θ,d.fit,hprob,hrest y hy⟩⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
