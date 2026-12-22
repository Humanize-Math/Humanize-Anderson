import Critical.TangentSweepSensor
import Critical.AnnulusPointBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepAdvanceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 84000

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


open Slice
namespace Room

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (V : UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "ht₀" => stamp_pos s i


private theorem sweep_operator {T : UnitTorusOperator} {D : ℝ} (hd : 0 ≤ D)
    (ht : ∀ f g : UnitTorusL2, ‖f‖ = 1 → ‖g‖ = 1 → ‖⟪f,T g⟫_ℂ‖ ≤ D) :
    ‖T‖ ≤ D := by
  rw [← show ‖T.restrictScalars ℝ‖ = ‖T‖ from T.norm_restrictScalars]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hd
  intro g hg
  change ‖T g‖ ≤ D
  by_cases hh : T g = 0
  · simpa only [hh,norm_zero] using hd
  have he := norm_pos_iff.mpr hh
  let c := (‖T g‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖T g‖⁻¹ := by unfold c; rw [norm_inv,Complex.norm_real,
    Real.norm_of_nonneg he.le]
  have hv := ht (c • T g) g (by rw [norm_smul,hc,inv_mul_cancel₀ he.ne']) hg
  rw [inner_smul_left,norm_mul,RCLike.norm_conj,hc,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg he.le,
    pow_two,inv_mul_cancel_left₀ he.ne'] at hv
  exact hv


theorem sweep_unchanged
    (ha : 4 ≤ A) (he : leak n₀ ≤ 1) (hl : i ≤ j) :
    ‖smoothCell (stamp_pos s j) (sandwich (c₀) z v.2.1 V)‖ ≤
      (2*sweepCost s 1)^2 * h.sweepMass hi z v V := by
  let H := torusFourierHeat (L:=1) (stamp s j) (stamp_pos s j).le
  have hh : stamp s i ≤ stamp s j := by
    unfold stamp
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (s.grid.increasing (Nat.succ_le_succ hl) hj) (by norm_num))
      (sq_nonneg _)
  have hg (f : UnitTorusL2) (hf : ‖f‖ = 1) : Prefilter (ht₀) 1 0 (H f) := by
    have hu := heat_prefilter (ht₀) (stamp_pos s j) hh f
    rwa [hf] at hu
  have hm := h.sweepMass_nonneg hi z v V
  have hd : (c₀).b.ref.D = (d₀).b.ref.D :=
    (h.kinetic_stage _).trans (h.kinetic_stage _).symm
  have hb : (c₀).S ≤ 2*(c₀).base :=
    Tangent.Reading.base_lower _ (by rw [h.face_time hj]; exact s.grid.unit _ hj)
  refine sweep_operator (mul_nonneg (sq_nonneg _) hm) ?_
  intro f g h₁ h₂
  change ‖⟪f,H (sandwich (c₀) z v.2.1 V (H g))⟫_ℂ‖ ≤ _
  rw [show ⟪f,H (sandwich (c₀) z v.2.1 V (H g))⟫_ℂ =
      ⟪H f,sandwich (c₀) z v.2.1 V (H g)⟫_ℂ from (torusFourierHeat_inner_symmetric _ _ _).symm]
  have hs := sweepCost_nonneg s zero_le_one
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (c₀).base_pos)
  refine (sweep_form (c₀) (d₀) z hd (h.sweep_return hj hi z zero_le_one ha hl (hg f h₁))
    (h.sweep_return hj hi z zero_le_one ha hl (hg g h₂)) hs
    (by unfold leak; positivity) he v.2.1 V).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg hs (c₀).positive.le) (mul_le_mul_of_nonneg_left hb hs) 2) hm).trans_eq ?_
  ring

theorem sweep_delta {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a : Contact Y δ) (z : Y)
    (hu : a.S ≤ 1) (e : State) (U V : UnitTorusOperator) :
    ‖sandwich a z e V - sandwich a z e U‖ ≤ (4/δ^2)*‖V-U‖ := by
  have hp := a.positive
  have hd := a.pos
  have hb := a.base_pos
  have hg : ‖a.G z‖ ≤ a.S/δ := (a.solve z).choose_spec.2
  rw [Shot.sandwich,Shot.sandwich,←smul_sub,←mul_sub,add_sub_add_left_eq_sub,←sub_mul,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity)]
  have he : a.S/δ ≤ (2*a.base)/δ :=
    div_le_div_of_nonneg_right (Tangent.Reading.base_lower _ hu) hd.le
  have hk := hg.trans he
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hk ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))
      (norm_nonneg _) (by positivity))) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem sweep_smooth {τ : ℝ} (ht : 0 < τ) (T : UnitTorusOperator) :
    ‖smoothCell ht T‖ ≤ ‖T‖ := by
  let H := torusFourierHeat (L := 1) τ ht.le
  have he : ‖H‖ ≤ 1 := torusFourierHeat_norm_le _ _
  refine (norm_mul_le H (T*H)).trans ((mul_le_of_le_one_left (norm_nonneg _) he).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) he)

theorem sweep_stable
    (ha : 4 ≤ A) (he : leak n₀ ≤ 1) (hl : i ≤ j) (U : UnitTorusOperator) :
    ‖smoothCell (stamp_pos s j) (sandwich (c₀) z v.2.1 U)‖ ≤
      (2*sweepCost s 1)^2 * h.sweepMass hi z v V + (4/β^2)*‖U-V‖ := by
  have hd := sweep_delta (c₀) z
    (by rw [h.face_time hj]; exact s.grid.unit _ hj) v.2.1 V U
  have hs := (sweep_smooth (stamp_pos s j) (sandwich (c₀) z v.2.1 U - sandwich (c₀) z v.2.1 V)).trans hd
  rw [smoothCell,sub_mul,mul_sub] at hs
  let X := smoothCell (stamp_pos s j) (sandwich (c₀) z v.2.1 U)
  let Y := smoothCell (stamp_pos s j) (sandwich (c₀) z v.2.1 V)
  have he' : ‖X-Y‖ ≤ (4/β^2)*‖U-V‖ := hs
  have hh : ‖X‖ ≤ ‖Y‖ + ‖X-Y‖ := by simpa only [sub_add_cancel,add_comm ‖X-Y‖] using norm_add_le (X-Y) Y
  exact hh.trans (add_le_add (h.sweep_unchanged hj hi z v V ha he hl) he')

end Room
end Gauge
end Critical.Shield.Method.Vary
