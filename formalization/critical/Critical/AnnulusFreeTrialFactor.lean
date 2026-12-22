import Critical.AnnulusEvenRequest
import Critical.TangentDuoCrudeLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialMatchedFactorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 490000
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


open Shot.Backheat





theorem trial_factor (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2) (x : TangentV) (hj : j ≤ endIndex) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    let X := Tangent.Match.trial a b p.g x
    0 ≤ d.request p z.size x X j → forward (r₀) p.g X ≠ 0 →
    Shot.factor A (r₀) p.g X ≤ Real.exp (8*A)*d.request p z.size x X j := by
  intro z p X hh hx
  let T := Real.exp A
  have ha' := h.ready.large.trans d.fit.low
  have ht : 2 ≤ T := by unfold T;linarith only [ha',Real.add_one_le_exp A]
  have ht' : 1 ≤ T := by linarith only [ht]
  have hr : (T^3)⁻¹ ≤ (r₀) := by
    unfold T
    rw [←Real.exp_nat_mul,←Real.exp_neg]
    push_cast
    exact (Real.exp_le_exp.mpr (by linarith only [d.fit.low])).trans d.fit.origin.1
  have h₁ : T⁻¹ ≤ w.2.1.2.1 := by
    unfold T
    rw [←Real.exp_neg]
    exact (h₀).annular_coupling ha'
  have hu : (T^2)⁻¹ ≤ z.size := by
    have h₃ : N⁻¹ ≤ N^(-1/50:ℝ) := by
      simpa only [Real.rpow_neg_one] using
        (Real.rpow_le_rpow_of_exponent_le h.ready.large (by norm_num : (-1:ℝ) ≤ -1/50))
    have h₄ : T⁻¹ ≤ N⁻¹ := inv_anti₀ (zero_lt_one.trans_le h.ready.large)
      (d.fit.low.trans (by unfold T;linarith only [Real.add_one_le_exp A]))
    rw [←inv_pow,sq]
    exact mul_le_mul h₁ (h₄.trans h₃) (by unfold T;positivity) hg.le
  have hw : (T^3)⁻¹ ≤ p.W j := weight_lower ht' hr (d.fit.pos hj)
    ((Real.log_nonpos_iff (d.fit.pos hj).le).mp ((d.radius_upper hj).trans
      (by linarith only [ha'])))
  obtain ⟨h₂,h₃,h₄⟩ := matched_bounds h hg hq ha hb d.fit.low
  have hn := d.request_norm p x X ht' hu hw
  have hx' : ‖X‖ ≤ Real.exp (7*A)*d.request p z.size x X j := by
    refine ((matched_trial ht h₂ h₃ (h₄.trans ht') x).trans
      (mul_le_mul_of_nonneg_left hn (sq_nonneg _))).trans_eq ?_
    rw [←mul_assoc,←pow_add]
    unfold T
    rw [←Real.exp_nat_mul]
    norm_num
  have hf := d.trial_request h hg hq ha hb x hj
  rw [Shot.factor,if_neg hx,max_le_iff]
  constructor
  · rw [←Real.norm_eq_abs]
    exact ((norm_fst_le X).trans hx').trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [s.pos])) hh)
  rw [div_le_iff₀ (Real.exp_pos _),mul_right_comm,←Real.exp_add]
  exact hf.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [s.pos])) hh)

theorem trial_clip_size {V : Input} {Y : ℝ} (ha : 0 ≤ A) (hy : 0 ≤ Y)
    (hv : ‖V‖ ≤ Real.exp (13*A)*Y) :
    let T := min Y (readingLimit A*‖V‖)
    0 ≤ T ∧ ‖V‖ ≤ Real.exp (13*A)*T := by
  intro T
  have h := readingLimit_pos A
  have he : 1 ≤ readingLimit A := (Real.one_le_exp_iff.mpr ha).trans (readingLimit_ge A)
  refine ⟨le_min hy (mul_nonneg h.le (norm_nonneg _)),?_⟩
  unfold T
  rcases le_total Y (readingLimit A*‖V‖) with h₁|h₁
  · rwa [min_eq_left h₁]
  rw [min_eq_right h₁]
  exact (le_mul_of_one_le_left (norm_nonneg _) he).trans
    (le_mul_of_one_le_left (mul_nonneg h.le (norm_nonneg _))
      (Real.one_le_exp_iff.mpr (by positivity)))

end Board
end Gauge
end Critical.Shield.Method.Vary
