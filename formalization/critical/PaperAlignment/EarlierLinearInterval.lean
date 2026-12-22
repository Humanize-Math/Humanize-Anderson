import PaperAlignment.EarlierLinearLocality
import PaperAlignment.EarlierNear

/-! Motion intervals at distances at least a constant times the logarithmic scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ



open Alarm.OffBall






def MotionRemote (e : s.Shot t) (i k : ℕ) (X : TangentV) (H D α : ℝ) :=
  ∀ (u : PT) (m₀ R : ℝ), D*A ≤ m₀ → m₀*Real.exp t ≤ R →
  ∀ l ≤ endIndex,
  ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (testing R u.1)).space] Y ∧
    Bound ((ν₀).restrict ((h₀).safe (s.grid.firstFace t))) 128
      (fun z => d.annularEntry e i k X u z - Y z)
      (2*(Real.exp (-α*m₀) * d.paperMajor X H l))

theorem earlier_interval_linear (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) :
    ∃ α > (0:ℝ), ∀ M₀ : ℝ, ∃ D : ℝ, 16 ≤ D ∧ ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {i k} (hi : i ≤ k) (hk : k ≤ Tangent.Radii.count N A θ)
        {t : ℝ} (e : s.Shot t), s.grid.firstFace t < s.grid.k → -A ≤ t →
        (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
        d.MotionRemote e i k X H D α := by
  obtain ⟨α,hα,h⟩ := earlier_linear_locality W φ m B family (by decide : 0 < 128)
  refine ⟨α,hα,?_⟩
  intro M₀
  obtain ⟨D,hD,h⟩ := h M₀
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with N he
  intro A θ M C J s w d hM g hw hv X H hf hs i k hi hk t e hj ht hr x u R hu hR l hl
  obtain ⟨U,hU,hU'⟩ := he d hM g hw hv X hf hs hk hj e.arc ht hr x u hu l hl
  obtain ⟨V,hV,hV'⟩ := he d hM g hw hv X hf hs (hi.trans hk) hj e.arc ht
    (fun j hj => hr j (hj.trans_le hi)) x u hu l hl
  exact ⟨_,(hU.sub hV).mono (rawInfo_mono (Metric.closedBall_subset_closedBall hR)) le_rfl,
    d.annularEntry_bound e hi hk X x (by decide) (hU' _ (by decide)) (hV' _ (by decide))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary