import PaperAlignment.PowerLensContactApply
import PaperAlignment.PowerLensContactUnion

/-! The two physical events, restricted here to a common spatial scale. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactGate : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Alarm.OffBall Alarm.OffBall.Source Room
variable [HeatRatio]
variable {D γ : ℝ} {a v o : ℕ}

def ScaleGate (d : Board s w N θ M) (y : ℝ) (S : Set (ℕ → Ω)) :=
  (∃ (j : ℕ) (hj : j ≤ s.grid.k) (ht : y ∈ s.grid.arc j) (p : PT),
    S = {z | A^(-1/8:ℝ) < entrySizeRatio (d.room.self_of_nhds.contact hj ht) p (Real.exp y) z}) ∨
  (∃ j < s.grid.k, Real.exp y ≤ Real.sqrt (s.grid.t (j+1)) ∧
    ∃ i : Fin (s.grid.tiles j).n, S = d.room.self_of_nhds.alarmCell j i)

def LensSmallRates (d : Board s w N θ M) (r Q : ℝ) :=
  ∀ y : ℝ, y ≤ -β*A → ∀ {S}, d.ScaleGate y S →
  MeasurableSet S ∧ ∀ (x : UnitTorus) (R : ℝ), R ≤ Real.exp y/A^20 →
    Cloud.SmallConclusion ν₀ (rawInfo W (Metric.closedBall x R)).space S A r Q

theorem gate_small_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q:ℝ) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), Family m → 103 < m.H → q.δ ≤ β →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ r : ℝ, ∀ᶠ A in atTop,
      ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {x₀ : State} (d : Board s (-A,x₀,0) N θ M),
        Trajectory.Body.Safe β J A x₀ → Through (s.sample x₀) P (-β*A) R → d.LensSmallRates r Q := by
  filter_upwards [Room.calibrated_small_events W φ β hβ hu Q] with B he
  intro q m hf hh hδ
  filter_upwards [he m hf hh hδ] with R he
  filter_upwards [he] with J he
  intro r
  filter_upwards [he r] with A he
  intro N θ M s x₀ d hx hrun y hy S hS
  obtain ⟨h,ha,hk⟩ := he s x₀ hx hrun
  rcases hS with ⟨j,hj,ht,p,rfl⟩ | ⟨j,hj,hj',i,rfl⟩
  · exact ⟨measurableSet_lt measurable_const (entry_measRatio _ _ _),fun x r hr =>
      hk hj ht hy p x _ (Metric.closedBall_subset_closedBall hr)⟩
  · refine ⟨m.readMask_meas W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 j i,?_⟩
    intro x r hr
    exact ha j hj i x _ (Metric.closedBall_subset_closedBall
      (hr.trans (div_le_div_of_nonneg_right hj' (pow_nonneg s.pos.le _))))

theorem contact_gate_old
    (hr : ContactReady A c γ a (v+o)) (hD : 0 ≤ D) (hH : 0 ≤ H) (hd : D ≤ Real.exp A*H)
    (hp : d.ShortPointOrders hσ X 128 (Real.exp (c*A)*D))
    (ht : d.ShortTailOrders hσ X 128 D γ c)
    (hk : k ≤ endIndex) (hj : j ≤ s.grid.k) (h : t ∈ s.grid.arc j)
    (hy : t ≤ -Critical.Budget.a*A) (hi : ∀ i < k, rad i ≤ Real.exp t) (p : PT)
    (hb : Bound ν₀ 128 (d.shortRowEntry hσ hk X hj h p) (A^a*H))
    (he : d.LensSmallRates (128*((a:ℝ)+(↑(v+o):ℝ)+3)) (256*(c+4)))
    (h₁ : y ≤ -β*A) (h₂ : 16*A^2*Real.exp t ≤ Real.exp y/A^20)
    {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)) (hI : (I.card:ℝ) ≤ A^o)
    (hS : ∀ i ∈ I, d.ScaleGate y (S i)) :
    Bound ν₀ 128 ((⋃ i ∈ I, S i).indicator (d.shortRowEntry hσ hk X hj h p)) ((A^v)⁻¹*H) := by
  refine contact_union I S s.pos hH hI hb.measured ?_
  intro i' hi'
  obtain ⟨hs,he'⟩ := he y h₁ (hS _ hi')
  exact ⟨hs,d.contact_old_row hσ hr hD hH hd hp ht hk hj h hy hi p hb hs (he' _ _ h₂)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
