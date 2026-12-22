import Critical.AnnulusRateCell
import Critical.ResetChargeLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateImpactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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

local notation "ν₁" => (volume : Measure UnitTorus)


theorem occupied_impact {l : ℕ} (z : ℕ → Ω) (D : UnitTorusOperator)
    (u : UnitTorusL2) {F G : ℝ} (hG : 0 ≤ G)
    (hc : ∀ x, |h.maskRate l z 0 D x|/s.grid.t (l+1) ≤ G)
    (hu : ∀ᵐ x ∂ν₁, ‖Sync.heat (s.grid.pos (l+1)) s.rolling_good.2.1.1 u x‖ ≤ F) :
    |(⟪u,s.update l (h.maskRate l z 0 D) u⟫_ℂ).re| ≤
      q.setup.M * G * F^2 * h.occupied l z := by
  classical
  let t := s.grid.t (l+1)
  have ht := s.grid.pos (l+1)
  let Φ := Sync.heat ht s.rolling_good.2.1.1
  let Q := h.maskRate l z 0 D
  let B := G*t*F^2
  have hb : 0 ≤ B := mul_nonneg (mul_nonneg hG ht.le) (sq_nonneg _)
  let R (i : Fin (s.grid.tiles l).n) :=
    (region s l i).indicator (fun _ => (h.alarmCell l i).indicator (fun _ => B) z)
  have hi (i) : Integrable (R i) (ν₁) :=
    (integrable_const _).indicator (measurable_region s l i)
  have hr (i) : (∫ x, R i x ∂ν₁) =
      B * (h.alarmCell l i).indicator (fun _ => (ν₁).real (region s l i)) z := by
    unfold R
    rw [integral_indicator (measurable_region s l i),setIntegral_const,smul_eq_mul]
    by_cases hz : z ∈ h.alarmCell l i <;> simp [hz,mul_comm]
  have hx : |∫ x, Q x * ‖Φ u x‖^2 ∂ν₁| ≤ B * h.occupied l z := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (integrable_finset_sum Finset.univ (fun i _ => hi i)) ?_).trans_eq ?_
    · filter_upwards [hu] with x hx
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖Φ u x‖)]
      let i := (s.grid.tiles l).label x
      have hi' : x ∈ region s l i := rfl
      refine le_trans (b := R i x) ?_ (Finset.single_le_sum (f := fun i => R i x)
        (fun k _ => indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => hb) z) x)
        (Finset.mem_univ _))
      unfold R
      rw [indicator_of_mem hi']
      by_cases hz : z ∈ h.alarmCell l i
      · rw [indicator_of_mem hz]
        exact mul_le_mul ((div_le_iff₀ ht).mp (hc x))
          (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _) (mul_nonneg hG ht.le)
      have hh : Q x = 0 := h.silent l z 0 D i hz x rfl
      rw [indicator_of_not_mem hz,hh,abs_zero,zero_mul]
    · rw [integral_finset_sum _ (fun i _ => hi i),occupied,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hr i
  change |(⟪u,Screen.correction q.setup.M t Φ (Screen.multiplication Q) u⟫_ℂ).re| ≤ _
  rw [Screen.correction_inner,Screen.multiplication_inner,Complex.re_ofReal_mul,
    Complex.ofReal_re,abs_mul,abs_of_nonneg (div_nonneg q.setup.nonneg ht.le)]
  refine (mul_le_mul_of_nonneg_left hx (div_nonneg q.setup.nonneg ht.le)).trans_eq ?_
  unfold B t
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
