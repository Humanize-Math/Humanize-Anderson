import Critical.SpatialRestartAggregate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartPanelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartPanelSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartPanelBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
attribute [local fun_prop] continuous_physicalHeatVector

/-- A joint version of the genuine thermal response at one previous
radius. On a single event of probability one the version agrees at
every pair of endpoints with the physical operator, restricted to the
safe event at this radius. -/
structure Panel (hk : k ≤ endIndex) (X : TangentV) where
  read : (PT) → (ℕ → Ω) → ℝ
  joint : Measurable (Function.uncurry read)
  actual : ∀ᵐ z ∂ν₀, ∀ t,
    read t z = (zone).indicator (fun z => d.oldSize hk (le_refl k) X z t) z
  low : ∀ t, Bound ν₀ 128 (read t) ((load₀).D k X / scaling w A (r₀) X)
  high : ∀ t, Bound ν₀ 256 (read t) (raw)

theorem panel (h : d.ThermalReserve 256) (hk : k ≤ endIndex) (X : TangentV) :
    Nonempty (d.Panel hk X) := by
  let T := d.current hk hk X
  let E := (h₀).safe (level s N θ k)
  let σ := scaling w A (r₀) X
  have hs : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hm : MeasurableSet E := (h₀).safe_meas (s.scheduled d.fit d.small hk).bound
  have hT : AEStronglyMeasurable (E.indicator T) ν₀ :=
    (aestronglyMeasurable_indicator_iff hm).mpr (d.row_mem hk X)
  let V := hT.mk (E.indicator T)
  let f (z : Op × (PT)) := ‖Reading.report (d.site hk).positive z.1 z.2‖ / σ
  have hf : Continuous f := by
    unfold f Reading.report physicalHeatSmoothedKernel
    fun_prop
  let Y (t : PT) (z : ℕ → Ω) := f (V z,t)
  have hy : Measurable (Function.uncurry Y) := by
    have hu : Measurable V := hT.stronglyMeasurable_mk.measurable
    exact hf.measurable.comp ((hu.comp measurable_snd).prodMk measurable_fst)
  have he : ∀ᵐ z ∂ν₀, ∀ t,
      Y t z = E.indicator (fun z => d.oldSize hk (le_refl k) X z t) z := by
    filter_upwards [hT.ae_eq_mk] with z hz
    intro t
    change f (V z,t) = _
    change E.indicator T z = V z at hz
    rw [←hz]
    by_cases hE : z ∈ E
    · rw [Set.indicator_of_mem hE,Set.indicator_of_mem hE]
      rfl
    simp [Set.indicator,hE,f,Reading.report,physicalHeatSmoothedKernel]
  have hY (t : PT) : AEStronglyMeasurable (Y t) ν₀ :=
    (hy.comp measurable_prodMk_left).aestronglyMeasurable
  refine ⟨⟨Y,hy,he,?_,?_⟩⟩
  · intro t
    have hv := (d.entry_128 hk X t).norm.scale σ⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le),←div_eq_inv_mul] at hv
    refine (hv.indicator hm).major (hY t) ?_
    have ht (z) : d.sampleEntry hk X t z =
        Reading.report (d.site hk).positive (T z) t := by
      unfold sampleEntry Shot.blockEntry Reading.report T current site
      rfl
    filter_upwards [he] with z hz
    rw [hz t]
    by_cases hE : z ∈ E
    · rw [Set.indicator_of_mem hE,Set.indicator_of_mem hE,smul_eq_mul,←div_eq_inv_mul,ht]
      exact le_rfl
    rw [Set.indicator_of_not_mem hE,Set.indicator_of_not_mem hE]
  intro t
  obtain ⟨Q,hQ,hq⟩ := d.mixed_envelope h (by decide) hk (le_refl k) X
  refine hQ.major (hY t) ?_
  filter_upwards [he,hq] with z hz hu
  rw [hz t]
  by_cases hE : z ∈ E
  · rw [Set.indicator_of_mem hE,oldSize,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hs.le),div_le_iff₀ hs,mul_comm]
    exact hu t
  rw [Set.indicator_of_not_mem hE,norm_zero]
  exact norm_nonneg _


end Board
end Gauge
end Critical.Shield.Method.Vary
