import Critical.SpatialFourthLedger
import Critical.AnnulusFreeGradientHomogeneous

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)
local notation "r₀" => Real.sqrt (s.grid.t (i+1))

open Spatial.Fourth
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (π : ℕ → H →L[ℝ] RealTorusL2)

theorem scale_energy (c : ℝ) (Q : C(UnitTorus,ℝ)) :
    Spatial.Gate.energy (c • Q) = |c| * Spatial.Gate.energy Q := by
  unfold Spatial.Gate.energy
  simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_pow,integral_const_mul,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs]

theorem normalized_energy {G : ℝ} (hk : k ≤ s.grid.k) (ha : h.EnergyBound π k G z)
    (d : H) (i : ℕ) (hi : i < k) :
    Spatial.Gate.energy (h.incidence π i z d) ≤ G * s.grid.t (i+1) * ‖d‖ := by
  let v := ‖d‖⁻¹ • d
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases hd : d = 0
    · simp [hd]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  have he : ‖d‖ • v = d := by
    by_cases hd : d = 0
    · simp [hd,v]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hd) d
  calc
    _ = Spatial.Gate.energy (‖d‖ • h.incidence π i z v) := by
      rw [← h.incidence_scale π (hi.trans_le hk),he]
    _ ≤ _ := by
      rw [scale_energy,abs_of_nonneg (norm_nonneg _),mul_comm]
      exact mul_le_mul_of_nonneg_right ((ha v hv).2.1 i hi) (norm_nonneg _)

theorem layer_energy {G : ℝ} (hk : k ≤ s.grid.k) (ha : h.EnergyBound π k G z)
    (d : H) (i : ℕ) (hi : i < k) :
    q.setup.M / s.grid.t (i+1) * Spatial.Gate.energy (h.incidence π i z d) ≤
      q.setup.M * G * ‖d‖ := by
  have ht := s.grid.pos (i+1)
  refine (mul_le_mul_of_nonneg_left (h.normalized_energy π hk ha d i hi)
    (div_nonneg q.setup.nonneg ht.le)).trans_eq ?_
  field_simp
  ring

end Gauge.Room
end Critical.Shield.Method.Vary
