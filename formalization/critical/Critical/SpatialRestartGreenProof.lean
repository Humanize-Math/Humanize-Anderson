import Critical.SpatialRestartGreenClear
import Critical.SpatialRestartGreenCoarse
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGreenProofFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartGreenProofSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGreenProofBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartGreenProofVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

/-- Only the old-time response is measured. The exceptional part tests the
actual returned vectors, before subtraction of the free bridge. -/
def GreenReadings (X : TangentV) (j : ℕ) (H κ : ℝ) : Prop :=
  ∀ hj : j < endIndex,
    let a := d.site (j:=j+1) hj
    let b := d.site (j:=j) hj.le
    let V := d.current (j:=j) (k:=j+1) hj.le hj X
    let μ := d.pointLaw (j+1)
    (∀ u:PT, Bound μ 128 (fun z=> Reading.report b.positive (V z) u) (N^(1/100:ℝ)*H)) ∧
    ∀ p : PT,
      let ν := μ.restrict (d.greenFailure hj κ p)
      (∀ u:PT, Bound ν 128 (fun z=> Reading.report b.positive (V z) u) (N^(-1/5:ℝ)*H)) ∧
      Bound ν 128 (fun z=> Green.image a b z (V z) p) (N^(-1/5:ℝ)*H)

variable {d} in
theorem GreenReadings.trial {g : Green.Scheme β heatCost} (h : d.GreenReadings X j H g.κ)
    (hr : Regime C N θ) (hm : 0 ≤ H) (hlarge : 800 ≤ N) (hn : Green.Ready g N)
    (hs : s.Account (Real.exp (2*A))) (hf : 1/β ≤ Real.exp A)
    (hf' : 4/β^2 ≤ Real.exp A) (hc : 0 ≤ c) (hsc : d.Scalable X H c)
    {F : ℝ} (hd : 0 ≤ F)
    (ht : 2*Real.exp (8*A)*F*Real.exp (-(γ*(A/2)^2)) ≤ Green.allowance (c+12) A)
    (hw : ∀ (hj : j < endIndex) (z : ℕ → Ω) (x : UnitTorus),
      WarmLeg (d.site (j:=j+1) hj) z x (A/2) F γ)
    (hl : rad j ≤ rad (j+1)) :
    d.GreenTrial X j H := by
  refine ⟨hlarge,g,hn,?_⟩
  intro hj a b V μ p
  let S := d.greenFailure hj g.κ p
  obtain ⟨h₁,h₂⟩ := h hj
  obtain ⟨h₃,h₄⟩ := h₂ p
  let E := Green.allowance (c+12) A
  have hco := d.green_coarse hj hr hs hf' hm hsc
  have h₀' : 0 ≤ c+12 := by positivity
  refine ⟨E,_,S,Green.allowance_le h₀' s.pos.le,(Real.exp_pos _).le,
    Green.allowance_pay hm hn.1 d.fit.low (le_refl _),hco,h₁,
    d.greenFailure_meas hj g.κ p,?_,h₃,h₄⟩
  filter_upwards [ae_restrict_mem (d.greenFailure_meas hj g.κ p).compl] with z hz
  exact d.green_clear g hj hr hs hf hn.1 h₀' hl hd ht (hw hj) hz

end Board
end Gauge
end Critical.Shield.Method.Vary
