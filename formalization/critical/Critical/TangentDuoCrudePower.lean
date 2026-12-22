import Critical.TangentDuoCrudeStart
import Critical.TangentDuoCrudeZone
import Critical.AnnulusFreeCrudeSandwich

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudePowerLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}

open Shot
open scoped ContinuousMap

open VaryMatrix
namespace Room
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)


variable {x : State} (a : s.Room (-A,x,0)) {z : ℕ → Ω} {k n : ℕ}

def crudeDepth (m : Method q.setup) :=
  1+q.setup.loss.K*(q.setup.M*crudeGain m)

theorem crude_step_sq (hk : k ≤ s.grid.k) (ha : 1 ≤ A) (hm : crudeDepth m ≤ A) :
    crudePriceStep m k ≤ A^2 := by
  have ht := q.setup.nonneg
  have hc := crudeGain_nonneg m
  have hp := s.pos
  have h₀ : (k:ℝ) ≤ q.setup.loss.K*A := (Nat.cast_le.mpr hk).trans s.grid.count
  calc
    _ ≤ A+q.setup.loss.K*A*(q.setup.M*crudeGain m) :=
      add_le_add ha (mul_le_mul_of_nonneg_right h₀ (by positivity))
    _ = crudeDepth m*A := by unfold crudeDepth; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hm hp.le).trans_eq (sq A).symm

def crudePower (A : ℝ) (n : ℕ) :=
  A^(2*(n+1)+2)*Real.exp (2*A)

theorem crude_jet (hk : k ≤ s.grid.k) (hg : 1 ≤ x.2.1*A)
    (ha : 1 ≤ A) (hm : crudeDepth m ≤ A) (hu : crudeStart B ≤ A)
    (hr : crudeReserve q B ≤ A) (hz : z ∈ a.safe k)
    (hfull : ∀ q₀ : ℝ, ∀ j < k, a.feasible z q₀ n j = Set.univ) (e : State) :
    s.reserve*‖e‖ ≤ crudePower A n*‖e‖ ∧
    ‖a.jet (0,e,0) s.surface k z‖ ≤ crudePower A n*‖e‖ := by
  have hp := s.pos
  let Y := A^2*Real.exp (2*A)*‖e‖
  have h₁ : s.reserve*‖e‖ ≤ Y := by
    refine mul_le_mul_of_nonneg_right ((crude_reserve s).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (hr.trans (le_self_pow₀ ha (by decide)))
      (Real.exp_pos _).le
  have h₂ : ‖a.initialJet (0,e,0) s.surface z‖ ≤ Y := by
    refine (a.crude_initial hg ha (a.safe_good hz).1 e).trans ?_
    unfold Y
    rw [sq]
    gcongr
  have h₃ : ‖((0,e,0) : Input)‖*s.reserve ≤ Y := by
    rw [Prod.norm_def, Prod.norm_def (e,(0:State)),norm_zero,norm_zero,
      max_eq_left (norm_nonneg e),max_eq_right (norm_nonneg e),mul_comm]
    exact h₁
  have he : crudePower A n*‖e‖ = (A^2)^(n+1)*Y := by
    unfold Y crudePower
    rw [pow_add,pow_mul]
    ring
  rw [he]
  have hy : 0 ≤ Y := (norm_nonneg _).trans h₂
  exact ⟨h₁.trans (le_mul_of_one_le_left hy (one_le_pow₀ (one_le_pow₀ ha))),
    (a.crude_velocity_bound hk h₂ h₃ hfull).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans (crudePriceStep_one m k)) (crude_step_sq hk ha hm) _) hy)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
