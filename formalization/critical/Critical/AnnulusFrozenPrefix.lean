import Critical.AnnulusBallPrefixCost
import Critical.TransitFrozenInput

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenPrefixGauge : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000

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
local instance annulusFrozenPrefixSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenPrefixBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem frozen_prefix_pair {z z' : ℕ → Ω} (hj : j ≤ s.grid.k) (hz : h.Accurate j z)
    (hz' : h.Accurate j z') :
    dist (h.frozenV j z) (h.frozenV j z') ≤
      prefixRate m j * dist (h.tape j z) (h.tape j z') := by
  have hu : ‖coupling h.data.i.strength h.data.i.ε‖ ≤ 8 := by
    change ‖h.data.g‖ ≤ 8
    rw [Real.norm_of_nonneg ((div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)).trans h.coupling_min)]
    exact h.coupling_max
  have hi := (h.tape_initial hz hz').trans (mul_le_mul_of_nonneg_right hu dist_nonneg)
  have hc := motion_rate s (by linarith only [s.large])
  rw [motionBudget_eq] at hc
  have h₀ := amplification_nonneg m
  rw [dist_eq_norm,prefixRate,mul_assoc]
  refine (frozen_history h z z' hj (by positivity) hi (h.tape_aux hz hz')).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_of_mul_le_mul_left hc (Real.exp_pos _)) dist_nonneg)
  rw [add_mul]
  have hh := jitter_nonneg
  have hm := q.setup.nonneg
  refine add_le_add (le_refl _) ?_
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)

theorem frozen_prefix_lip (hj : j ≤ s.grid.k) :
    LipschitzWith (Real.toNNReal (prefixRate m j)) (h.frozenV_factor hj).choose := by
  let V := (h.frozenV_factor hj).choose
  let S := {z | h.Accurate j z ∧ V (h.tape j z) = h.frozenV j z}
  have hd := (h.shifts_tape j).dense (h.measured_tape j)
    (show ∀ᵐ z ∂ν₀, z ∈ S from (h.accurate j).and (h.frozenV_factor hj).choose_spec.2)
  have hc : Continuous V := (h.frozenV_factor hj).choose_spec.1.continuous
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (prefixRate_nn _ _)]
  refine hd.denseRange_val.induction_on₂
    (p:=fun x y => dist (V x) (V y) ≤ prefixRate m j * dist x y) ?_ ?_ x y
  · exact isClosed_le ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd))
  rintro ⟨_,u,⟨hu,he⟩,rfl⟩ ⟨_,v,⟨hv,hf⟩,rfl⟩
  simp only [Subtype.coe_mk,he,hf]
  exact h.frozen_prefix_pair hj hu hv

theorem frozen_prefix_cost {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, ∀ x, ‖h.frozenNoise π j z x‖ ≤ prefixRate m j * ‖h.combined π j x‖ := by
  filter_upwards [(h.frozenInput π hj).derivative] with z hz
  intro x
  rw [frozenNoise,dif_pos hj]
  have hh := price_part hz (h.frozen_prefix_lip hj) (h.combined π j x)
  rw [Real.coe_toNNReal _ (prefixRate_nn _ _)] at hh
  exact hh


end Room
end Gauge
end Critical.Shield.Method.Vary
