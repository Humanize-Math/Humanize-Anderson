import Critical.AnnulusEvenHeight

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenRequestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000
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





theorem matched_bounds (h : Regime C N θ) {a b : ℝ} (hg : 0 < g) (hq : g^2*N ≤ 64)
    (ha : |a| ≤ N) (hb : |b| ≤ (2+C)*(g^2)^2) (hN : N ≤ A) :
    |a| ≤ Real.exp A ∧ |b| ≤ Real.exp A ∧ |g| ≤ 1 := by
  have hn := h.ready.large
  have he : N ≤ Real.exp A := hN.trans (by linarith only [Real.add_one_le_exp A])
  have hu : g ≤ 1 := (h.weak hg hq).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have h₁ : 2+C ≤ N := by
    have hh : N^θ ≤ N := by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (by linarith only [h.short] : θ ≤ 1)
    linarith only [h.constant,h.low,hh]
  refine ⟨ha.trans he,?_,(abs_of_pos hg).le.trans hu⟩
  exact hb.trans ((mul_le_mul h₁ (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hg.le hu))
    (sq_nonneg _) (zero_le_one.trans hn)).trans ((mul_one _).le.trans he))

theorem trial_request (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2) (x : TangentV) (hj : j ≤ endIndex) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    let X := Tangent.Match.trial a b p.g x
    ‖forward (r₀) p.g X‖ ≤ Real.exp (13*A)*d.request p z.size x X j := by
  intro z p X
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
  refine (matched_forward ht hr h₁ X).trans ((mul_le_mul_of_nonneg_left
    ((matched_trial ht h₂ h₃ (h₄.trans ht') x).trans
      (mul_le_mul_of_nonneg_left hn (sq_nonneg _))) (by positivity)).trans_eq ?_)
  rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add]
  unfold T
  rw [←Real.exp_nat_mul]
  norm_num

end Board
end Gauge
end Critical.Shield.Method.Vary
