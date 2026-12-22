import Critical.SpatialRestartClean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartActiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartActiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartActiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

open Alarm.OffBall

theorem active_energies (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hb : 0 < b) (K : ℝ)
    (hw : (4*(max 0 (sensor_exponent q m.H)+56)+4)/
      (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K).choose_spec.choose ≤ m.C)
    (hloc : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) (family : Alarm.Family m)
    (hclip : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (ha : SensorIdentity W φ m B)
    (hb' : HeatedPlates W φ m B (plateDepth (frozenExponent q m.H K)))
    (hc : RestartCover W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ θ : ℝ, ∀ᶠ A in atTop,
      ∀ {N M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
        w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
        ∀ j, d.ActiveEnergies j χ := by
  have hp := given_plate W φ q hB m.H hb K rfl hw hloc family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) hclip hT hh hδ hβ hg
  have hs := arbitrary_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hg hc.1 hc.2
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually hp,ht.eventually hs,ht.eventually hb'] with R hp hs hb'
  filter_upwards [hp,hs,hb'] with J hp hs hb'
  intro χ hχ θ
  have hη : 0 < rowRate θ χ/4 := div_pos (rowRate_pos hχ θ) (by norm_num)
  filter_upwards [hp hη,hs,hb' hη probeConstant_nonneg] with A hp hs hb'
  intro N M s w d hP hS j k _ _ hk
  let p := s.scheduled d.fit d.small hk
  have hy := d.radius_upper hk
  have hthrough : Through (s.rolling (-w.1) w.2.1) P
      (Real.log (Tangent.Radii.radius N A θ k)) (2*R) :=
    fun i hi t h ht => hS i hi t h (ht.trans hy)
  have he := hs d.room hP hS p hy
  obtain ⟨E,hE,hE',h₀'⟩ := hb' d.room p.bound p.arc hP hy hthrough
  obtain ⟨F,hF,hF',_,h₁⟩ := hp d.room p.bound hP (d.before_level hk)
    (fun h => (ha h p.bound).1) (d.through_level hk hS)
  refine d.energy_clean hk ha he hF hF' ?_ hE hE' h₀'
  filter_upwards [h₁ _ (coord_le _)] with z hz
  exact fun hv hi => (hz hv hi).2

end Board
end Gauge
end Critical.Shield.Method.Vary
