import Critical.SpatialRestartRelayOutage
import Critical.SpatialRestartLadder
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenShelterPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


theorem shelter_price {N A H : ℝ} (hn : 1 ≤ N) (ha : N ≤ A) (hh : 0 ≤ H) :
    (A^32)⁻¹*H ≤ N^(-15:ℝ)*H := by
  have hp := zero_lt_one.trans_le hn
  have hp' := hp.trans_le ha
  have hr : N^(-15:ℝ) = (N^(15:ℕ))⁻¹ := by
    rw [Real.rpow_neg hp.le,←Real.rpow_natCast]
    norm_num
  rw [hr]
  refine mul_le_mul_of_nonneg_right ?_ hh
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact (pow_le_pow_left₀ hp.le ha 15).trans (pow_le_pow_right₀ (hn.trans ha) (by decide))

theorem shelter_cut_price (D : ℕ) :
    ∀ᶠ A : ℝ in atTop, ∀ {H : ℝ}, 0 ≤ H →
      A^D*H*Real.exp (-(A/(80*256))) ≤ (A^32)⁻¹*H := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(D+32:ℕ)) (1/(80*256))
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with A h ha H hH
  rw [Real.rpow_natCast,pow_add,show -(1/(80*256))*A = -(A/(80*256)) by ring] at h
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hH
  rw [←one_div,le_div_iff₀ (by positivity),mul_right_comm]
  exact h

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shelter_failure {i : ℕ} (hj : j ≤ endIndex) (hr : Regime C N θ)
    (hj' : pdepth θ 32 < j) (hi : i ≤ j) (hi' : j-(pdepth θ 32+1) ≤ i)
    (x : UnitTorus) :
    (h₀).safe (ind j) \ d.shelter i j x ⊆ (h₀).safe (ind j) \ d.relayCalm j x := by
  have he : nearFace s N θ j ≤ ind i := by
    rw [nearFace,if_neg (not_le.mpr hj')]
    exact d.level_le (hi.trans hj) hi' hr
  rintro z ⟨hz,hz'⟩
  refine ⟨hz,fun hh => hz' ⟨hz,?_⟩⟩
  intro l hl
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hl
  exact hh.2 l (Finset.mem_Ico.mpr ⟨he.trans ha,hb⟩)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shelter_reduce {D : ℕ} {S : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℂ}
    (hs : S ⊆ (h₀).safe (ind j))
    (hp : (ν₀).real S ≤ Real.exp (-A/80))
    (hf : Capped (d.pointLaw j) 256 Y (A^D*H))
    (hc : A^D*H*Real.exp (-(A/(80*256))) ≤ (A^32)⁻¹*H) :
    Capped ((ν₀).restrict S) 128 Y ((A^32)⁻¹*H) := by
  letI : IsFiniteMeasure (d.pointLaw j) := by unfold pointLaw; infer_instance
  have hν : (ν₀).restrict S ≤ d.pointLaw j := Measure.restrict_mono hs le_rfl
  refine (relay_curtail hf hν ?_).mono hc
  rwa [Measure.real,Measure.restrict_apply_univ]

end Board
end Gauge
end Critical.Shield.Method.Vary
