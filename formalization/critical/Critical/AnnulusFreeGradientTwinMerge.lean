import Critical.AnnulusFreeGradientTwinRule
import Critical.AnnulusFreeGradientTwinObserved
import Critical.AnnulusFreeGradientSingleRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientTwinMergeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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

open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularGradientTwinMergeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientTwinMergeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum

open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

local notation "π₀" => coord (endLevel+1)
local notation "t₀" => 1/(ord:ℝ)
local notation "i₀" => level s N θ j

variable {κ Y : ℝ}

open Room (HeatedColumn column)

local notation "D₂" => Real.exp (-256*((historyExponent m+63)*A))

local notation "ε₀" => 1/N^12

open Room (ScaledEighth)


open Shot.Backheat Room
local notation "D₃" => Real.exp (-256*((historyExponent m+64)*A))


variable {n : ℕ} {γ δ ξ : ℝ} {t : UnitTorus}

omit [Nonempty Ω] in
theorem observed_twins (hj : j < endIndex)
    (ht : d.TamePrefix j n K γ δ C ξ)
    (hs : d.SensorPrices j n κ)
    (hd : d.SingleData hj.le n κ)
    (hr : d.TwinRule j n K H γ δ C ξ κ)
    (hu : d.CloseColumns hj t)
    (hc : d.CloseReadings hj t K H κ) : d.ObservedPairs hj n κ t := by
  obtain ⟨hl,E,hE,hμ,he⟩ := ht
  obtain ⟨F,hF,hμf,hf⟩ := hs
  obtain ⟨G,hG,hμg,hg⟩ := hd
  have ha := (h₀).resolved_safe (endLevel+1) hl
  have hb : (ν₀).real G ≤ D₃ :=
    hμg.trans (Real.exp_le_exp.mpr (by linarith only [s.pos]))
  unfold ObservedPairs
  intro a hτ
  refine ⟨E ∪ F ∪ G,(hE.union hF).union hG,?_,?_,?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hμ hμf)) hb).trans_eq (by ring))
  · filter_upwards [hg] with z h h' hz
    exact h (fun hn => h' (Or.inr hn)) hz
  intro i
  let hU := (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le
  filter_upwards [hu i,hc i,(Twin.first ν₀ hU).quasiMeasurePreserving.ae ha,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae ha,
    (Twin.first ν₀ hU).quasiMeasurePreserving.ae hg,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hg,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hf]
    with z hcol hclose ha₁ ha₂ hg₁ hg₂ hf₂ h₁ h₂ hs₁ hs₂ p hp
  have hm := (hg₁ (fun hn => h₁ (Or.inr hn)) hs₁).1
  have hm' := (hg₂ (fun hn => h₂ (Or.inr hn)) hs₂).1
  have henergy := (hf₂ (fun hn => h₂ (Or.inl (Or.inr hn))) hs₂ hm').1
  have ht₁ := he z.1 (fun hn => h₁ (Or.inl (Or.inl hn)))
  have ht₂ := he z.2 (fun hn => h₂ (Or.inl (Or.inl hn)))
  obtain ⟨hbase,hprice,hcap,hnear⟩ := hclose p hp
  refine ⟨hcol p hp,fun v => ?_⟩
  exact hr hl z.1 z.2 ht₁ ht₂ hs₁ hs₂ hm hm' (ha₁ hs₁) (ha₂ hs₂) henergy
    (View.baseAt t i p).2 ((σ₁)/16) hbase hprice hcap hnear _

end Board
end Gauge
end Critical.Shield.Method.Vary
