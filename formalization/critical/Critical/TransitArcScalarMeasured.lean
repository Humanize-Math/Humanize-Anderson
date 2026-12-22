import Critical.TransitArcScalarRecheck

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPairedAdvanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PairedRuns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ) (hβ : β ≤ 1/100000000) : Prop :=
  ∀ᶠ J in atTop, ∀ C₀ ≥ (0:ℝ), ∀ U ≥ (0:ℝ), ∀ η > (0:ℝ),
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ η ∧ ∀ᶠ M in atTop,
    ∀ c > (0:ℝ), ∀ F ≥ (0:ℝ), ∀ G ≥ (0:ℝ),
      ∃ f d₀ H D₀ : ℝ, 0 < f ∧ f ≤ c ∧ F ≤ d₀ ∧ G ≤ H ∧ 0 < D₀ ∧
        ∀ᶠ N in atTop, ∀ {A y r v σ : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          s.OrbitSite b r v y N σ J R C₀ L →
          PairedReturn s b L r v σ N θ M D₀ J R C₀ f d₀ (endCharge C₀ R U) H hβ

theorem SensorSetup.paired_advance {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000) :
    ∀ᶠ R in atTop, PairedRuns W φ m B R hβ → Batch.AdaptiveWindows W φ m B R ξ := by
  have hd : DecisionJets W φ m B := sensor_jets W φ m B
  have ht := h.return_grids hcover hsc hB family hnorm hT hh hδ hβ hg
  obtain ⟨c,hc,hc',hf⟩ := h.frost_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
    (by positivity : 0 < ξ/1024)
  have hw := h.frost_windows hwidth hsc hB family hnorm hT hh hδ hβ hg hd hξ hu₀
  filter_upwards [hf,hw,ht,eventually_ge_atTop (0:ℝ)] with R hf hw ht hR
  intro hrun
  filter_upwards [hf,hw,ht,hrun,path_inputs W φ m family hB hT hβ hR] with J hf hw ht hj hi
  obtain ⟨U,hU,hf⟩ := hf
  intro C₀ hC₀ β₀ hβ₀
  obtain ⟨θ,hθ,hθ',hr⟩ := hj C₀ hC₀ U hU (min (ξ/100000) (1/5000000000)) (by positivity)
  obtain ⟨hθ₀,hθ₁⟩ := le_min_iff.mp hθ'
  obtain ⟨M,hr,ht⟩ := (hr.and (ht θ hθ hθ₁)).exists
  have hu : 16*θ ≤ ξ/1024 := by linarith only [hθ₀,hξ]
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ₁ hu
  obtain ⟨α,hα,hα₀,hw⟩ := hw θ M hθ hθ₁ hθ₀ β₀ hβ₀
  obtain ⟨K',hK'⟩ := Meter.leading_bounds.exists
  obtain ⟨G,hG⟩ := eventually_atTop.1
    (Meter.leading_bounds.and (eventually_ge_atTop (2*K'/β)))
  obtain ⟨f,d₀,H,D₀,hf₀,hfc,hF',hH',hD,hr⟩ :=
    hr c hc F (by linarith only [hF]) (max 0 G) (le_max_left _ _)
  have hfd : 0 ≤ d₀ := by linarith only [hF,hF']
  have hfd' : 2 ≤ d₀ := by linarith only [hF,hF']
  obtain ⟨hH,hKH⟩ := hG H ((le_max_right _ _).trans hH')
  have hfβ := hfc.trans hc'
  refine ⟨d₀,α,f,scalarFactor C₀ R U,hf₀,hfβ,hfd',hα,hα₀,scalarFactor_large C₀ R U,?_⟩
  let C := max 1 Reading.charge
  filter_upwards [hf C f d₀ (le_max_left _ _) (le_max_right _ _) hf₀ hfc hF' C₀ K' H
      hC₀ hK' hH ((div_le_iff₀' q.beta).mp hKH), hw,hr,ht D₀ hD,hi f hf₀ hfβ d₀ hfd,
    eventually_ge_atTop |D₀|] with N hf hw hr ht hi hn
  intro A hNA _ g y _ _
  intro b r v σ L e a Q h₀ hrr hs ha hd hQ hq _
  obtain ⟨d,p,hsig,hline,hcheck⟩ := ht (U:=U) (H:=H) e (hi A hNA) (hr e)
  have hD₀ := hn.trans hNA
  obtain ⟨hprice,hrot⟩ := hf d p hsig hline hD₀ (hi A hNA) e.interior e.safe
    e.size e.small e.free (v:=v) (L:=L) e.positive e.unit e.mass e.slope e.terminal hcheck
  exact ⟨hw e d p hsig hline hD₀ hprice hrr hs ha hd hQ hq d₀ hfd',hrot y ⟨e.start,e.stop⟩⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
