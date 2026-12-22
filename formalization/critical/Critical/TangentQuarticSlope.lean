import Critical.TangentQuarticRate
import Critical.TangentQuarticPlate
import Critical.SpatialRestartFourthPlate
import Critical.SpatialRestartFourthChain
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticDualSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records d.room.self_of_nhds (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

variable {t γ : ℝ} {D : ℕ}

open Alarm.OffBall

local instance quarticDualSlopeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance quarticDualSlopeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Spatial

variable {η : ℝ}

/-- The subexponential fourth-moment estimate gives every earlier response
needed in the quiet comparison. The exceptional set can depend on the pair
of observation points and on the earlier index. -/
theorem mid_power (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : Clipping W φ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hs : DecisionJets W φ m B) (hK : Gauge.sensorWidth W φ m B K ≤ m.C)
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/100000000 → ∀ᶠ A in atTop,
    ∀ {N M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
        ∀ i : ℕ, d.PulseSlope i (frozenExponent q m.H K) := by

  obtain ⟨he,hsoft⟩ := Room.joint_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) hc hT hh hδ hβ
  have hw := Room.joint_heat_on_plate W φ m hB family hsoft hT hh hδ hβ hg
  have hv' := Room.dual_plate W φ q hB m.H zero_lt_one K (m:=m)
    rfl hK hloc family he hsoft hT hh hδ hβ hg
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually hw,ht.eventually hv'] with R hw hv
  filter_upwards [hw,hv] with J hw hv
  intro θ hθ hθ'
  have hη : 0 < θ/8 := by positivity
  filter_upwards [hw hη pulse_const_nonneg,hv hη (by linarith only [hθ']),
    dual_line_price q hθ] with A hw hv hcost
  intro N M s w d hP hThrough i hi p
  let a := d.site hi
  have hℓ := (d.level_open hi).le
  have ht := (s.scheduled d.fit d.small hi).arc
  have ht' := d.radius_upper hi
  have hThrough' : ∀ y ≤ -A/100, Through (s.rolling (-w.1) w.2.1) P y (2*R) :=
    fun _ hy i hi t hu h => hThrough i hi t hu (h.trans hy)
  have he' := ht.1.trans ht'
  obtain ⟨E,hE,hm,hy⟩ := hw d.room hℓ ht hP ht' (hThrough' _ ht')
  obtain ⟨F,hF,hf,hp⟩ := hv d.room hℓ hP he' (fun g => (hs g hℓ).1) (hThrough' _ he')
  obtain ⟨_,hs,hn⟩ := hs d.room.self_of_nhds hℓ
  have hY : 0 ≤ frozenExponent q m.H K := by linarith only [slot_exponent m K]
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hm hf).trans (clip_pulse_pair hY (by linarith only [s.large]))),?_⟩
  have ha := s.pos
  have hr : 1 ≤ Real.exp (A^(θ/8)) := Real.one_le_exp_iff.mpr (by positivity)
  have hq := hp (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _)
  filter_upwards [ae_restrict_mem (d.room.self_of_nhds.safe_meas hℓ),ae_restrict_of_ae hq] with z hz hz' hnot
  rw [hs] at hz'
  have hu : a.S ≤ 1 := d.room.self_of_nhds.observation_time hℓ ht
  exact (d.dual_line_bound a p z (hz' (fun h => hnot (.inr h)) hz) hu hr
    (zero_le_one.trans hr) (hy z (fun h => hnot (.inl h))) (hn _ z)).trans
    (div_le_div_of_nonneg_right (hcost ((Nat.cast_le.mpr hℓ).trans s.grid.count))
      (pow_nonneg a.positive.le _))

end Board
end Gauge
end Critical.Shield.Method.Vary
