import PaperAlignment.EarlierTrueJoin
import PaperAlignment.EarlierNearScale
import PaperAlignment.CrudeSeparation
import PaperAlignment.EarlierPanelRMS

/-! The measurable signed row and its earlier square integral use exactly the same normalization. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {d} {X : TangentV} {r κ : ℝ} {e : s.Shot y} {g : TrueRule q}
local notation "σ₀" => scaling w A (r₀) X


theorem Panel.read_from_row {hi : i ≤ endIndex} (hp : d.Panel hi X) (p : PT) {D : ℝ} :
    let a := s.scheduled d.fit d.small hi
    Capped ((ν₀).restrict (d.room.self_of_nhds.safe (ind i))) 128
      (d.rowEntry hi X a.bound a.arc p) D →
    Bound ν₀ 128 (hp.read p) (D/(σ₀)) := by
  intro a h
  let S := d.room.self_of_nhds.safe (ind i)
  have hσ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hm := d.room.self_of_nhds.safe_meas a.bound
  have hc := (h.bound (d.rowEntry_measured hi X a.bound a.arc p)).norm
  have he := (hc.indicator hm).scale (σ₀)⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),←div_eq_inv_mul] at he
  refine he.major (hp.low p).measured ?_
  have hR (z : ℕ → Ω) : d.rowEntry hi X a.bound a.arc p z =
      Reading.report (d.site hi).positive (d.current hi hi X z) p := by
    rw [d.rowEntry_block hi X a p]
    rfl
  filter_upwards [hp.actual] with z hz
  rw [hz p]
  by_cases hs : z ∈ S
  · rw [Set.indicator_of_mem hs,smul_eq_mul,←div_eq_inv_mul,Set.indicator_of_mem hs,hR]
    exact le_rfl
  rw [Set.indicator_of_not_mem hs,norm_zero]
  exact norm_nonneg _

theorem Panel.read_height {hi : i ≤ endIndex} (hp : d.Panel hi X) (p : PT)
    {k : ℕ} (hk : k ≤ endIndex) {H Y : ℝ} (hH : 0 ≤ H) (hY : 1 ≤ Y)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y / rad i ≤ Y) :
    Bound ν₀ 128 (hp.read p) (Y*d.paperMajor X H k/(σ₀)) := by
  have hh := hp.low p
  rw [d.reading_charge i hi] at hh
  refine hh.mono (div_le_div_of_nonneg_right ?_ (Shot.factor_pos A _ w.2.1.2.1 X).le)
  exact (d.charge_le_paperMajor hi X hH).trans (d.earlier_major_scale hi hk hH hY hl hu)

end Board
end Gauge
end Critical.Shield.Method.Vary