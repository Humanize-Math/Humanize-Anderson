import Critical.TangentSweepPrior
import Critical.AnnulusFreeCrudeChain

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepDurationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room

variable (h : s.Room w)

open Shot Alarm.OffBall Spatial.Gate
variable [StandardBorelSpace Ω] [Nonempty Ω]


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_tail {k d n : ℕ} (z : ℕ → Ω)
    (hu : ∀ q₀ : ℝ, ∀ j < k, h.feasible z q₀ n j = Set.univ) :
    ∀ q₀ : ℝ, ∀ j < k+d, h.feasible z q₀ (n+d) j = Set.univ := by
  intro q₀
  induction d with
  | zero => exact hu q₀
  | succ d ih =>
    intro j hj
    refine Set.eq_univ_of_forall (fun x => ?_)
    rw [Nat.add_succ,feasible,zone,Set.mem_setOf]
    intro hx i hi hd y hy
    have hz : y ∈ h.feasible z q₀ (n+d) i := by
      rw [ih i (hi.trans_le (Nat.le_of_lt_succ hj))]
      exact Set.mem_univ _
    exact hz

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_advance (s : Gauge W φ m B A) {k d : ℕ} (hk : k+d < s.grid.k) :
    s.grid.logPoint k + (d:ℝ)*Real.log (1+q.setup.g)/2 = s.grid.logPoint (k+d) := by
  have hp := q.setup.ratio
  induction d with
  | zero => simp
  | succ d ih =>
    have he := ih (Nat.lt_of_succ_lt hk)
    have hu : s.grid.logPoint (k+d+1) = s.grid.logPoint (k+d) +
        Real.log (1+q.setup.g)/2 := by
      rw [Mesh.logPoint,Mesh.logPoint,min_eq_left (show k+d+1 ≤ s.grid.k from hk.le),min_eq_left (show k+d ≤ s.grid.k from (Nat.lt_of_succ_lt hk).le),
        Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.log_rpow (s.grid.pos _),
        Real.log_rpow (s.grid.pos _),←s.grid.full (k+d) hk,Real.log_mul
          (by positivity) (s.grid.pos _).ne']
      ring
    rw [Nat.cast_succ, Nat.add_succ, hu, ←he]
    ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_full {z : ℕ → Ω} {γ : ℝ} {k n l : ℕ}
    (ht : h.SweepThin z k n γ)
    (hk : k ≤ s.grid.k) (hh : s.Account (Real.exp (2*A)))
    (hg : 0 < γ) (hl : 4 < (l:ℝ)*γ) :
    ∀ q₀ : ℝ, ∀ j < k, h.feasible z q₀ ((n+1)*l) j = Set.univ := by
  have ha := s.pos
  have hq : 1 ≤ Real.exp (γ*A)^2 := one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity))
  have hd : 0 ≤ rangeFactor s := by have hm := m.size; unfold rangeFactor; positivity
  intro q₀ j hj
  refine Spatial.Gate.Sparse.zone_full ht hq hd (fun i _ => (s.grid.pos (i+1)).le)
    (fun i j hi hj => s.grid.increasing (Nat.succ_le_succ hi.le) (hj.trans_le hk))
    (fun i hi => s.grid.first (i+1) (hi.trans_le hk)) hj ?_
  refine (s.grid.unit _ (hj.trans_le hk)).trans_lt ?_
  rw [←div_lt_iff₀ s.startTime_pos]
  refine hh.start.trans_lt ?_
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_lt_exp]
  push_cast
  linarith only [mul_lt_mul_of_pos_right hl ha,ha]

end Room
end Gauge
end Critical.Shield.Method.Vary
