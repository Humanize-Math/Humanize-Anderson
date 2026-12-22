import Critical.SpatialTotalGiven
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalEnergyCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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
open scoped ContinuousMap
namespace Board
variable {C : ℝ} {i l : ℕ}

open Room Spatial Spatial.Gate
local notation "τ" => s.grid.t (i+1)
local notation "ν" => (volume : Measure UnitTorus)
variable {S G : ℝ} {D : ℝ}

theorem multiplied_power (Q : C(UnitTorus,ℝ)) (u : UnitTorusL2)
    (hc : 0 ≤ C) (hu : ∀ᵐ y ∂ν, ‖u y‖ ≤ C) :
    ‖Screen.multiplication Q u‖ ≤ C * Spatial.Gate.energy Q := by
  refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg hc (energy_nn _)) ?_
  have hi : Integrable (fun y => (Q y)^2) ν :=
    (Q.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←complexL2_integral_norm_sq,mul_pow,energy_sq,←integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.const_mul _) ?_
  filter_upwards [hu,torusMultiplication_coe (extendField Q) u] with y hy hv
  change ‖torusMultiplication (extendField Q) u y‖^2 ≤ _
  rw [hv,norm_mul,mul_pow]
  change ‖(Q y:ℂ)‖^2 * _ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _)

theorem applied_mark (Q : C(UnitTorus,ℝ)) (u : UnitTorusL2)
    (hc : 0 ≤ C) (he : Spatial.Gate.energy Q ≤ D*τ)
    (hu : ∀ᵐ y ∂ν, ‖Sync.heat (s.grid.pos (i+1)) s.rolling_good.2.1.1 u y‖ ≤ C) :
    ‖s.update i Q u‖ ≤ q.setup.M * C * D := by
  let T := Sync.heat (s.grid.pos (i+1)) s.rolling_good.2.1.1
  have ht := s.grid.pos (i+1)
  have hn := s.rolling_good.2.1.1
  have hf : ‖T.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos hn))
      (by positivity : 0 < Real.sqrt (τ)/20) (Seed.χ_measurable _)
      (Seed.χ_range _) (Seed.χ_inner ht)).contract
  have hp := div_nonneg q.setup.nonneg ht.le
  change ‖((q.setup.M/(τ):ℝ):ℂ) • T.adjoint (Screen.multiplication Q (T u))‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left ((T.adjoint.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hf).trans
    ((multiplied_power Q _ hc hu).trans (mul_le_mul_of_nonneg_left he hc)))) hp).trans_eq ?_
  field_simp
  ring

theorem initial_pair (Q : C(UnitTorus,ℝ)) (a b : UnitTorusL2)
    (ha : Fourth.Cost a (C*S^2)) (hb : Fourth.Cost b (C*S^2)) (he : Spatial.Gate.energy Q ≤ 8) :
    ‖⟪a,perturbing Q b⟫_ℂ‖ ≤ 8 * Real.sqrt (C*S^2) := by
  rw [←inner_conj_symm,Complex.norm_conj]
  refine (hb.bilinear ha (extendField Q) (energy_nn Q) ?_).trans
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
  rw [energy_sq]
  exact le_of_eq (integral_congr_ae (.of_forall fun x => by
    change ‖(Q x:ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]))

end Board
end Gauge
end Critical.Shield.Method.Vary
