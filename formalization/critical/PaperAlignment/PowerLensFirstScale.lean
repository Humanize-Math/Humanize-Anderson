import PaperAlignment.PowerLensPrefixEntry
import PaperAlignment.EarlierTrialOrigin
import Critical.TransitFlatIdentity
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensFirstScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 780000
set_option maxRecDepth 3500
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


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot
open scoped ProbabilityTheory
variable {δ : ℝ} (hδ : 0 < δ)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem prefix_rolling_at_base {x : State}
    (hβ : β ≤ 1/100000000) (hS : Through (s.sample x) P (-β*A) (2*R)) :
    Through (s.rolling A x) P (-A/100) (2*R) := by
  rw [s.rolling_at_base]
  intro i hi y hy hu
  exact hS i hi y hy (hu.trans (by linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos]))

include d in
theorem prefix_trial_norm (hw : w ∈ Plate β J A) (h : Regime C N θ)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    {a b : ℝ} (ha : |a| ≤ N) (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2) (x : TangentV) :
    ‖Tangent.Match.trial a b w.2.1.2.1 x‖ ≤ A^6*trialInput w.2.1.2.1 N x := by
  have ht := d.origin_lower hw
  have hA := s.pos
  have h₁ : 2 ≤ A := by linarith only [s.large]
  have h₂ : 1 ≤ A := by linarith only [h₁]
  have hn := h.ready.large
  have hz : (A^2)⁻¹ ≤ w.2.1.2.1*N^(-1/50:ℝ) := by
    have h₃ : N⁻¹ ≤ N^(-1/50:ℝ) := by
      simpa only [Real.rpow_neg_one] using
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1:ℝ) ≤ -1/50))
    have h₄ : A⁻¹ ≤ w.2.1.2.1 := by rwa [← one_div,div_le_iff₀' hA]
    rw [←inv_pow,sq]
    exact mul_le_mul h₄ ((inv_anti₀ (zero_lt_one.trans_le hn) d.fit.low).trans h₃)
      (by positivity) hg.le
  have hu : ‖x‖ ≤ A^2 * trialInput w.2.1.2.1 N x := (inv_mul_le_iff₀ (by positivity : 0 < A^2)).mp
    (match_size h₂ hz x)
  have hgu : w.2.1.2.1 ≤ 1 := (h.weak hg hq).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have hb' : |b| ≤ A := by
    have h₃ : N^θ ≤ N := by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (by linarith only [h.short] : θ ≤ 1)
    have h₄ : 2+C ≤ N := by linarith only [h.constant,h.low,h₃]
    exact hb.trans ((mul_le_mul h₄ (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hg.le hgu))
      (sq_nonneg _) (zero_le_one.trans hn)).trans ((mul_one _).le.trans d.fit.low))
  have he := matched_trial h₁ (ha.trans d.fit.low) hb' ((abs_of_pos hg).le.trans (hgu.trans h₂)) x
  have he' := (he.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg A)))
  exact (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ A^2 from one_le_pow₀ h₂)).trans
    ((mul_le_mul_of_nonneg_left he' (sq_nonneg A)).trans_eq (by ring))

/-- The unperturbed row is independent of the width used to prepare later motions. -/
theorem first_window_eq {M₁ : ℝ} (d' : Board s w N θ M₁) (X : TangentV)
    (hj : j ≤ s.grid.k) (ht : y ∈ s.grid.arc j) (p : PT) :
    d.shortRowEntry hδ (Nat.zero_le _) X hj ht p =
      d'.shortRowEntry hδ (Nat.zero_le _) X hj ht p := by
  funext z
  simp only [shortRowEntry,runningRow,d.U_first,d'.U_first]

theorem first_entry_eq {M₁ : ℝ} (d' : Board s w N θ M₁)
    (hj : 0 < endIndex) (X : TangentV) (p : PT) :
    let e := s.scheduled d.fit d.small hj.le
    d.shortEntry hδ hj X p = d'.shortRowEntry hδ (Nat.zero_le _) X e.bound e.arc p := by
  intro e
  exact (d.short_entry_scheduled hδ hj X p).trans (d.first_window_eq hδ d' X e.bound e.arc p)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
