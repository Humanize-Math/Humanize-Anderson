import Critical.TransitFrozenSupport
import Critical.TransitHeatAmount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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

private theorem initial_price {i D : ℕ} (hj : j < s.grid.k) (hi : i ≤ j)
    (ht : s.grid.t (j+1) ≤ A^D*s.grid.t (i+1)) :
    Shot.price s i j * s.grid.t (j+1) ≤ 2*q.setup.M*q.setup.loss.K*A^(D+1) := by
  have ha := s.pos
  have hp := q.setup.nonneg
  have hi' := s.grid.pos i
  have hj' := s.grid.pos (j+1)
  have hc : s.grid.t (i+1) ≤ 2*s.grid.t i := by
    refine (s.grid.step i (hi.trans_lt hj)).2.trans (mul_le_mul_of_nonneg_right ?_ hi'.le)
    linarith only [q.setup.step,q.setup.small]
  have hw : s.grid.t (j+1) ≤ A^D*(2*s.grid.t i) :=
    ht.trans (mul_le_mul_of_nonneg_left hc (pow_nonneg ha.le _))
  have hk : 0 ≤ q.setup.loss.K*A := (Nat.cast_nonneg _).trans s.grid.count
  refine (mul_le_mul_of_nonneg_right (price_le s i j hj.le) hj'.le).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right s.grid.count (by positivity)) hw
    hj'.le (by positivity)).trans_eq ?_
  field_simp
  ring

namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) {X η C ε : ℝ} {d : ℕ}
local notation "c₀" => h.frozenFace hj
local notation "d₀" => h.frozenFace hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

private theorem frozen_size (hij : i ≤ j) :
    ‖(h.frozenStage j).V (restore W z) - (h.frozenStage i).V (restore W z)‖ ≤ Shot.price s i j := by
  induction hij with
  | refl => simp [Shot.price]
  | @step l hl ih =>
    have hu : ‖s.update l (h.frozenMask l z)‖ ≤ priceAt s l := by
      refine (update_norm s l (h.frozenMask l z) zero_le_one ?_).trans_eq (mul_one _)
      intro y
      have hr : h.frozenMask l z y ∈ Set.Icc (0:ℝ) 1 := ψ_range _
      rw [abs_of_nonneg hr.1]
      exact hr.2
    rw [h.frozen_step,add_sub_right_comm,Shot.price,Finset.sum_Ico_succ_top hl]
    exact (norm_add_le _ _).trans (add_le_add ih hu)

theorem frozen_patch_size (e : Envelope m A d K η C ε X) (hij : i ≤ j) (ht : t₀ ≤ A^d*t₁) :
    ‖increment (c₀) (d₀) z‖*t₀ ≤ 3*X := by
  have hc := h.frozen_size z hij
  have ha (a : Contact (ℕ → Ω) β) : ‖a.a.L a.s‖ ≤ a.S⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  have hh : ‖increment (c₀) (d₀) z‖ ≤ Shot.price s i j + ((c₀).S⁻¹+(d₀).S⁻¹) :=
    (norm_add_le _ _).trans (add_le_add hc ((norm_sub_le _ _).trans (add_le_add (ha _) (ha _))))
  rw [h.frozen_time hj,h.frozen_time hi] at hh
  refine (mul_le_mul_of_nonneg_right hh (s.grid.pos _).le).trans ?_
  have h₁ := (initial_price hj hij ht).trans e.count
  have h₂ : (t₁)⁻¹*t₀ ≤ X := ((inv_mul_le_iff₀ (s.grid.pos _)).mpr
    (ht.trans_eq (mul_comm _ _))).trans e.length_ratio
  rw [add_mul,add_mul,inv_mul_cancel₀ (s.grid.pos _).ne']
  linarith only [h₁,h₂,e.large]

end Room

end Gauge
end Critical.Shield.Method.Vary
