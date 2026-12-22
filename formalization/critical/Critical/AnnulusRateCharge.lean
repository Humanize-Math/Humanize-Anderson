import Critical.AnnulusRateImpact
import Critical.ResetChargeLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem full_impact {l : ℕ} (z : ℕ → Ω) (D : UnitTorusOperator)
    (u : UnitTorusL2) {G : ℝ} (hG : 0 ≤ G)
    (hc : ∀ x, |h.maskRate l z 0 D x|/s.grid.t (l+1) ≤ G)
    (hu : ‖u‖ ≤ 2/β) :
    |(⟪u,s.update l (h.maskRate l z 0 D) u⟫_ℂ).re| ≤ q.setup.M * G * (2/β)^2 := by
  let T := s.update l (h.maskRate l z 0 D)
  have ht := s.grid.pos (l+1)
  have hn : ‖T‖ ≤ q.setup.M * G := by
    refine (Shot.update_norm s l _ (mul_nonneg hG ht.le) (fun x =>
      (div_le_iff₀ ht).mp (hc x))).trans_eq ?_
    unfold Shot.priceAt
    field_simp
    ring
  have hh := q.beta
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm u (T u)).trans ?_)
  refine (mul_le_mul hu (T.le_of_opNorm_le hn _) (norm_nonneg _) (by positivity)).trans ?_
  rw [sq,← mul_assoc,mul_comm (2/β) (q.setup.M*G),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_nonneg q.setup.nonneg hG)

def sliceBill (E : Set (ℕ → Ω)) (F G : ℝ) (l : ℕ) (z : ℕ → Ω) :=
  q.setup.M*G*F^2*h.occupied l z + E.indicator (fun _ => q.setup.M*G*(2/β)^2) z

variable {E : Set (ℕ → Ω)} {F G : ℝ} {l : ℕ}

theorem sliceBill_nn (hG : 0 ≤ G) (z : ℕ → Ω) : 0 ≤ h.sliceBill E F G l z :=
  add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg q.setup.nonneg hG) (sq_nonneg _))
    (h.occupied_nn _ _))
    (indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg q.setup.nonneg hG) (sq_nonneg _)) z)

theorem sliceBill_int (he : MeasurableSet E) : Integrable (h.sliceBill E F G l) ν₀ :=
  ((h.occupied_int l).const_mul _).add ((integrable_const _).indicator he)

theorem sliceBill_price (ha : h.Activation j R) (hl : l < j) (hG : 0 ≤ G)
    (he : MeasurableSet E) (hr : (ν₀).real E ≤ Real.exp (-8*A)) :
    (∫ z, h.sliceBill E F G l z ∂ν₀) ≤
      q.setup.M*G*F^2*R + q.setup.M*G*(2/β)^2*Real.exp (-8*A) := by
  unfold sliceBill
  rw [integral_add ((h.occupied_int l).const_mul _) ((integrable_const _).indicator he),
    integral_const_mul,integral_indicator he,setIntegral_const,smul_eq_mul,mul_comm ((ν₀).real E)]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.occupied_bound ha hl)
    (mul_nonneg (mul_nonneg q.setup.nonneg hG) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg q.setup.nonneg hG) (sq_nonneg _)))

theorem sliceBill_bound (z : ℕ → Ω) (D : UnitTorusOperator)
    (u : UnitTorusL2) (hG : 0 ≤ G)
    (hc : ∀ x, |h.maskRate l z 0 D x|/s.grid.t (l+1) ≤ G)
    (hu : ‖u‖ ≤ 2/β)
    (he : z ∉ E → ∀ᵐ x ∂ν₁, ‖Sync.heat (s.grid.pos (l+1)) s.rolling_good.2.1.1 u x‖ ≤ F) :
    |(⟪u,s.update l (h.maskRate l z 0 D) u⟫_ℂ).re| ≤ h.sliceBill E F G l z := by
  unfold sliceBill
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz]
    exact (h.full_impact z D u hG hc hu).trans (le_add_of_nonneg_left (mul_nonneg
      (mul_nonneg (mul_nonneg q.setup.nonneg hG) (sq_nonneg _)) (h.occupied_nn _ _)))
  rw [indicator_of_not_mem hz,add_zero]
  exact h.occupied_impact z D u hG hc (he hz)

end Room
end Gauge
end Critical.Shield.Method.Vary
