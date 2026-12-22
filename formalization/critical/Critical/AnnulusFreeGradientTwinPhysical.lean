import Critical.AnnulusFreeGradientTwinScheduled
import Critical.AnnulusFreeGradientTwinTape
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientTwinPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularGradientTwinPhysicalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientTwinPhysicalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum

open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "t₀" => 1/(ord:ℝ)
local notation "i₀" => level s N θ j
local notation "rtime" => Real.log (rad j)
local notation "pairWidth" => 256*(1+|M|)*Real.log N*(rad j)

open Shot.Backheat

def CloseColumns (hj : j < endIndex) (t : UnitTorus) : Prop :=
  let a := d.site hj.le
  let hτ : 0 < a.S/16 := by linarith only [a.positive]
  ∀ i : C₁,
  ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le,
    ∀ p ∈ FreeSum.patch (t₀) (M*Real.log N) 0,
      let q := View.baseAt t i p
      ∀ x ∈ ({q.1,q.2} : Set UnitTorus),
        ‖a.G z.1 (physicalHeatVector hτ x) - a.G z.2 (physicalHeatVector hτ x)‖ ≤
          1/N^220

omit [Nonempty Ω] in
/-- Both translated endpoints can be observed through the common noise,
uniformly in the tile and without discarding any extra event. -/
theorem twin_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles)
    (ht : 0 < θ) (hu : θ ≤ 1/5000) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), w ∈ Plate β J A →
      ∀ {j} (hj : j < Tangent.Radii.count N A θ),
        ∀ t : UnitTorus, d.CloseColumns hj t := by
  obtain ⟨D,C,γ,hD,_,hγ,hpair⟩ := Room.matched_columns W φ m B hp
  obtain ⟨A₀,hA⟩ := eventually_atTop.mp hpair
  filter_upwards [eventually_ge_atTop (221/γ)] with M hM
  have hm : 221 ≤ γ*M := by rw [mul_comm];exact (div_le_iff₀ hγ).mp hM
  filter_upwards [regime (le_refl 0) ht hu,eventually_ge_atTop C,eventually_ge_atTop A₀,
    eventually_ge_atTop (800:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop D),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*φ.radius + 2*m.d.φ.radius))]
    with N hg hC ha hN hl hφ
  intro A J s w d hw j hj t
  unfold CloseColumns
  intro a hτ i
  have hr := d.fit.pos hj.le
  have hi := (d.scheduled_radius hg hj.le).1
  have hs := d.narrow hN hj.le le_rfl
  have hlog := hD.trans hl
  have hh : 1/(Tangent.Radii.order N A θ j : ℝ) = Tangent.Radii.radius N A θ j := by rw [one_div, inv_order hj]
  have hsize : D*Real.exp (Real.log (Tangent.Radii.radius N A θ j)) ≤ (256*(1+|M|)*Real.log N*(Tangent.Radii.radius N A θ j))/32 := by
    rw [Real.exp_log hr]
    exact View.twin_width hl (zero_le_one.trans hlog) hr
  have hprice : ∀ {x : UnitTorus} {R : ℝ}, D*Real.exp (Real.log (Tangent.Radii.radius N A θ j)) ≤ R →
      ∀ {z z' : ℕ → Ω}, matchOn (level s N θ j)
        (m.restoredTape W φ d.room.self_of_nhds.data.i s.grid (level s N θ j) z)
        (m.restoredTape W φ d.room.self_of_nhds.data.i s.grid (level s N θ j) z') x R →
      ∀ {τ : ℝ} (hτ' : 0 < τ), τ = a.S/16 →
        ‖a.G z (physicalHeatVector hτ' x) - a.G z' (physicalHeatVector hτ' x)‖ ≤
          C*Real.exp (-(γ*(R/Real.exp (Real.log (Tangent.Radii.radius N A θ j))))) := hA A (ha.trans d.fit.low) d.room.self_of_nhds hi
    (s.scheduled d.fit d.small hj.le).arc hs
  have hwidth : 0 ≤ 256*(1+|M|)*Real.log N*(Tangent.Radii.radius N A θ j) := by have := zero_le_one.trans hlog; positivity
  filter_upwards [d.twin_common hg hw hj hφ t i] with z hz p hpp q' x hx
  rw [hh] at hpp
  have he := View.twin_patch hlog hr t i hpp hx
  have hlocal := hz.shrink (y:=x) (ρ:=(256*(1+|M|)*Real.log N*(Tangent.Radii.radius N A θ j))/32) (by linarith only [he,hwidth])
  have hb := hprice hsize hlocal hτ rfl
  rw [Real.exp_log hr] at hb
  exact hb.trans (View.twin_power hγ hg.ready.large hC hr hm)

end Board
end Gauge
end Critical.Shield.Method.Vary
