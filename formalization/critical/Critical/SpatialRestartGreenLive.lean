import Critical.SpatialRestartGreenSupply
import Critical.SpatialRestartGreenStatistics
import Critical.TangentFlowPulseSupply
import Critical.AnnulusBallStats
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGreenLiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartGreenLiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGreenLiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartGreenLiveVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

open Alarm.OffBall

def greenChoice (q : Plan β) : Green.Scheme β heatCost :=
  Classical.choice (Green.scheme q.beta (by unfold heatCost; positivity))

def GreenObserved (X : TangentV) (j : ℕ) (H : ℝ) : Prop :=
  (∀ (hj : j < endIndex) (p : PT),
    (ν₀).real (d.greenFailure hj (greenChoice q).κ p) ≤ greenRisk N A) →
    d.GreenReadings X j H (greenChoice q).κ

theorem green_components (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (h₁ : Clipping W φ (256*(c+11)+10) B) (h₂ : Clipping W φ (256*((u+1)+2)) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {cost : ℝ} (hcost : 0 ≤ cost) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
    ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M)
      {j : ℕ} {X : TangentV} {H : ℝ}, w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      Regime C N θ → 0 ≤ H → ∀ (hj : j < Tangent.Radii.count N A θ),
        2*Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        d.Scalable X H cost → d.GreenObserved X j H →
        d.GreenReadings X j H (greenChoice q).κ ∧ ∀ x : PT, eLpNorm (d.transferError hj X x) 128 (d.pointLaw (j+1)) ≤
          ENNReal.ofReal (reserve N H) := by
  filter_upwards [step_statistics W φ m hB family hc hu h₁ h₂ hT hh hδ hβ hg,
    eventually_gt_atTop (0:ℝ)] with R hR hr
  filter_upwards [hR, Room.supply_cold W φ m hB family hT hh (by linarith only [hδ,q.beta]) hβ hg hr]
    with J hJ he
  obtain ⟨C,hC,hc'⟩ := he
  obtain ⟨n,_,χ,_,hs⟩ := hJ
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (hs 0)
  filter_upwards [hc',green_statistics (J:=J) (R:=R) W φ m B (greenChoice q) hC.le,
    green_supply W φ m B (greenChoice q) hcost,eventually_ge_atTop A₀]
    with N hp hb hS hN
  intro A θ M C w s d j X H hw hv g hm hj hl hr' hscale ho
  have ha := (h₀' A (hN.trans d.fit.low) d hw hv (k:=j+1) hj).2.2
  have hl' := (le_mul_of_one_le_left (d.fit.pos hj.le).le (by norm_num : (1:ℝ) ≤ 2)).trans hl
  have ht := hb hp d hw hv hj ha hl' hr'
  have ho' := ho (fun _ => ht)
  exact ⟨ho',(hS d g hm hscale hl' ho').green g hm hj hl hr'⟩

theorem green_live (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (h₁ : Clipping W φ (256*(c+11)+10) B) (h₂ : Clipping W φ (256*((u+1)+2)) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {cost : ℝ} (hcost : 0 ≤ cost) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
    ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M)
      {j : ℕ} {X : TangentV} {H : ℝ}, w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      Regime C N θ → 0 ≤ H → ∀ (hj : j < Tangent.Radii.count N A θ),
        2*Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        d.Scalable X H cost → d.GreenObserved X j H →
        ∀ x : PT, eLpNorm (d.transferError hj X x) 128 (d.pointLaw (j+1)) ≤
          ENNReal.ofReal (reserve N H) := by
  filter_upwards [green_components W φ m hB family hc hu h₁ h₂ hT hh hδ hβ hg hcost] with R hR
  filter_upwards [hR] with J hJ
  filter_upwards [hJ] with N hN
  intro A θ M C w s d j X H hw hv g hm hj hl hr' hscale ho
  exact (hN d hw hv g hm hj hl hr' hscale ho).2

variable {d} in
theorem GreenReadings.raise {a b κ : ℝ} (h : d.GreenReadings X j a κ)
    (hn : 0 ≤ N) (hab : a ≤ b) : d.GreenReadings X j b κ := by
  intro hj
  obtain ⟨hp,hq⟩ := h hj
  exact ⟨fun u => (hp u).mono (mul_le_mul_of_nonneg_left hab (by positivity)),
    fun p => ⟨fun u => ((hq p).1 u).mono (mul_le_mul_of_nonneg_left hab (by positivity)),
      (hq p).2.mono (mul_le_mul_of_nonneg_left hab (by positivity))⟩⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
