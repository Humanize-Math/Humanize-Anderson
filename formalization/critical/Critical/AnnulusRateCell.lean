import Critical.AnnulusRateRMS
import Critical.AnnulusRateLimit
import Critical.ResetChargeLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance annulusRateUnit : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

def region (s : Gauge W φ m B A) (l : ℕ) (i : Fin (s.grid.tiles l).n) :=
  (s.grid.tiles l).label ⁻¹' {i}

theorem measurable_region (s : Gauge W φ m B A) (l : ℕ) (i : Fin (s.grid.tiles l).n) :
    MeasurableSet (region s l i) :=
  (measurableSet_singleton i).preimage (s.grid.tiles l).meas

theorem region_price (s : Gauge W φ m B A) (l : ℕ) :
    ∑ i, (ν₁).real (region s l i) = 1 := by
  let f (i) := (region s l i).indicator (fun _ => (1:ℝ))
  have hi (i) : Integrable (f i) (ν₁) :=
    (integrable_const _).indicator (measurable_region s l i)
  have he (i) : (ν₁).real (region s l i) = ∫ x, f i x ∂ν₁ := by
    unfold f
    rw [integral_indicator (measurable_region s l i),
      setIntegral_const,smul_eq_mul,mul_one]
  rw [Finset.sum_congr rfl (fun i _ => he i),← integral_finset_sum _ (fun i _ => hi i)]
  have hs (x : UnitTorus) : ∑ i, f i x = 1 := by
    rw [Finset.sum_eq_single ((s.grid.tiles l).label x)]
    · simp [f,region]
    · intro i _ hne
      exact indicator_of_not_mem (show x ∉ region s l i from fun h => hne (Eq.symm h)) _
    · simp
  simp [hs]

def occupied (l : ℕ) (z : ℕ → Ω) :=
  ∑ i, (h.alarmCell l i).indicator (fun _ => (ν₁).real (region s l i)) z

theorem occupied_nn (l : ℕ) (z : ℕ → Ω) : 0 ≤ h.occupied l z :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => measureReal_nonneg) z

theorem occupied_meas (l : ℕ) (i : Fin (s.grid.tiles l).n) :
    MeasurableSet (h.alarmCell l i) :=
  m.readMask_meas W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 l i

theorem occupied_int (l : ℕ) : Integrable (h.occupied l) ν₀ := by
  apply integrable_finset_sum
  intro i _
  exact (integrable_const _).indicator (h.occupied_meas l i)

theorem occupied_bound (ha : h.Activation j R) {l : ℕ} (hl : l < j) :
    (∫ z, h.occupied l z ∂ν₀) ≤ R := by
  unfold occupied
  rw [integral_finset_sum _ (fun i _ => (integrable_const _).indicator (h.occupied_meas l i))]
  refine le_trans (Finset.sum_le_sum (g := fun i => R * (ν₁).real (region s l i)) ?_) ?_
  · intro i _
    rw [integral_indicator (h.occupied_meas l i),setIntegral_const,smul_eq_mul,
      alarmCell,m.readMask_real]
    exact mul_le_mul_of_nonneg_right (ha l hl i) measureReal_nonneg
  rw [← Finset.mul_sum,region_price,mul_one]

end Room
end Gauge
end Critical.Shield.Method.Vary
