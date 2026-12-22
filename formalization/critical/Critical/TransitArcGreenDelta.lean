import Critical.TransitArcGreenSource
import Critical.TangentSlotPulseShot
import Critical.TangentSlotPulseLine
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenDeltaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenDeltaSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenDeltaBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => M*Real.log N
local notation "T₀" => (2*(|M*Real.log N|+1))^4



open Shot
local notation "ind" => level s N θ

theorem point_delta (hj : j ≤ endIndex) (hk : k ≤ endIndex) (hi : i ≤ k)
    (X : TangentV) (p : PT) (z : ℕ → Ω) :
    let a := d.site hj
    let V := d.changeResponse X (hi.trans hk) hk (ind j)
    Reading.report a.positive (d.current hj hk X z) p =
      Reading.report a.positive (d.current hj (hi.trans hk) X z) p -
      ((a.S^3:ℝ):ℂ)*pulseChange a 0 V p z := by
  intro a V
  have he (r : ℕ) (hr : r ≤ endIndex) :
      Reading.report a.positive (d.current hj hr X z) p =
        Reading.report a.positive (Reading.carry a a (d.current hj (hi.trans hk) X z)) p +
        Reading.drift a a z (d.current hj (hi.trans hk) X z) p -
        Reading.jump a z (d.force hj hr X z-d.force hj (hi.trans hk) X z) p := by
    rw [d.current_eq hj hr,d.current_eq hj (hi.trans hk)]
    exact Reading.entry_restart a a z rfl rfl _ _ _ p
  have hv : d.force hj hk X z-d.force hj (hi.trans hk) X z = V z := by
    simp only [force,U,value,V,changeResponse,motion,sub_sub_sub_cancel_left,smul_sub,Complex.coe_smul]
  rw [he k hk,he i (hi.trans hk),hv,sub_self,←pulse_jump]
  simp only [Pi.zero_apply,sub_zero]
  have hz : Reading.jump a z 0 p = 0 := by simp [Reading.jump]
  rw [hz,sub_zero]

theorem change_batch (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (l : ℕ) :
    ∀ᵐ z ∂ν₀, ‖d.changeResponse X (hi.trans hk) hk l z‖ ≤
      scaling w A (r₀) X * (‖(h₀).jointRate (π₀) l z‖ * ‖d.batchSize hk X i z‖) := by
  filter_upwards [d.prefix_average hi hk X,d.term_integrable hk X] with z hz ht
  let U := (h₀).jointRate (π₀) l z
  let σ := scaling w A (r₀) X
  have hσ : 0 < σ := Shot.factor_pos _ _ _ _
  let Y := (d.motion hk X).perturb
  let Z := (d.motion (hi.trans hk) X).perturb
  change ‖(σ:ℂ) • (U (Z.average volume z) - U (Y.average volume z))‖ ≤ _
  refine (_root_.norm_smul_le (σ:ℂ) (U (Z.average volume z) - U (Y.average volume z))).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg hσ.le,norm_sub_rev,←map_sub]
  refine mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) hσ.le
  rw [show Y.average volume z - Z.average volume z =
      ∫ t, ∑ e ∈ d.batch hk i, Y.term t e z from hz]
  have hu : Integrable (fun t => ∑ e ∈ d.batch hk i, ‖Y.term t e z‖) volume :=
    integrable_finset_sum _ (fun e h => (ht e (Finset.mem_filter.mp h).1).norm)
  exact (norm_integral_le_of_norm_le hu (.of_forall fun _ => norm_sum_le _ _)).trans
    (Real.le_norm_self _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulseLine_small (hj : j ≤ endIndex) (z : ℕ → Ω) (p : PT)
    (hh : ∀ u : D₀, ‖d.cellSource hj z u p‖ ≤ H*‖u‖) (hH : 0 ≤ H) :
    (d.site hj).S^3 * ‖d.pulseLine (d.site hj) (ind j) z p‖ ≤ H := by
  have ht := (d.site hj).positive
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have he := pulse_jump (d.site hj) z p 0 (fun z => (h₀).jointRate (π₀) (ind j) z u)
  simp only [Pi.zero_apply,sub_zero] at he
  have hs : ‖d.cellSource hj z u p‖ =
      (d.site hj).S^3 * ‖d.pulseLine (d.site hj) (ind j) z p u‖ := by
    unfold cellSource
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    simp only [pulseChange,Pi.zero_apply,sub_zero]
    rfl
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact hs.ge.trans (hh u)

end Board
end Gauge
end Critical.Shield.Method.Vary
