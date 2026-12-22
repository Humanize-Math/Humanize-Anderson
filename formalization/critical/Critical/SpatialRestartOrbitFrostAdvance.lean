import Critical.SpatialRestartOrbitFrostRun

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostAdvancePathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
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

theorem SensorSetup.frost_advance {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000) :
    ∀ᶠ R in atTop, FrostRuns W φ m B R → Batch.AdaptiveWindows W φ m B R ξ := by
  obtain ⟨c,hc,hc',hf⟩ := h.frost_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
    (by positivity : 0 < ξ/1024)
  have hw := h.frost_windows hwidth hsc hB family hnorm hT hh hδ hβ hg hd hξ hu₀
  filter_upwards [hf,hw,eventually_ge_atTop (0:ℝ)] with R hf hw hR
  intro hrun
  filter_upwards [hf,hw,hrun,path_inputs W φ m family hB hT hβ hR] with J hf hw hj hi
  obtain ⟨U,hU,hf⟩ := hf
  intro C₀ hC₀ β₀ hβ₀
  obtain ⟨θ,M,hθ,hθ',hr⟩ := hj C₀ hC₀ U hU (min (ξ/100000) (1/5000000000)) (by positivity)
  obtain ⟨hθ₀,hθ₁⟩ := le_min_iff.mp hθ'
  have hu : 16*θ ≤ ξ/1024 := by linarith only [hθ₀,hξ]
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ₁ hu
  obtain ⟨α,hα,hα₀,hw⟩ := hw θ M hθ hθ₁ hθ₀ β₀ hβ₀
  obtain ⟨K',hK'⟩ := Meter.leading_bounds.exists
  obtain ⟨G,hG⟩ := eventually_atTop.1
    (Meter.leading_bounds.and (eventually_ge_atTop (2*K'/β)))
  obtain ⟨f,d₀,H,D₀,hf₀,hfc,hF',hH',hr⟩ :=
    hr c hc F (by linarith only [hF]) (max 0 G) (le_max_left _ _)
  have hfd : 0 ≤ d₀ := by linarith only [hF,hF']
  have hfd' : 2 ≤ d₀ := by linarith only [hF,hF']
  obtain ⟨hH,hKH⟩ := hG H ((le_max_right _ _).trans hH')
  have hfβ := hfc.trans hc'
  refine ⟨d₀,α,f,scalarFactor C₀ R U,hf₀,hfβ,hfd',hα,hα₀,scalarFactor_large C₀ R U,?_⟩
  let C := max 1 Reading.charge
  filter_upwards [hf C f d₀ (le_max_left _ _) (le_max_right _ _) hf₀ hfc hF' C₀ K' H
      hC₀ hK' hH ((div_le_iff₀' q.beta).mp hKH), hw,hr,hi f hf₀ hfβ d₀ hfd,
    eventually_ge_atTop |D₀|] with N hf hw hr hi hn
  intro A hNA _ g y _ _
  intro b r v σ L e a Q h₀ hrr hs ha hd hQ hq _
  obtain ⟨d,p,_,hsig,hline,hcheck⟩ := hr e
  have hD₀ := hn.trans hNA
  obtain ⟨hprice,hrot⟩ := hf d p hsig hline hD₀ (hi A hNA) e.interior e.safe
    e.size e.small e.free (v:=v) (L:=L) e.positive e.unit e.mass e.slope e.terminal hcheck
  exact ⟨hw e d p hsig hline hD₀ hprice hrr hs ha hd hQ hq d₀ hfd',hrot y ⟨e.start,e.stop⟩⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
