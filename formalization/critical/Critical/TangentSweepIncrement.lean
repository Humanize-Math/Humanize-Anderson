import Critical.TangentDuoCrudeZone
import Critical.TransitFrozenCoupling
import Critical.TransitCloudRun

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepIncrementInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(n₀)*(r₁)
variable {v : Input} {z : ℕ → Ω} {U : Op} {k : ℕ} {Y : ℝ}


variable {a : ℕ} {V : ℕ → Op}

/-- Price of the updates strictly after the chosen restart. -/
theorem sweep_updates {F : ℕ → C(UnitTorus,ℝ)} (hY : 0 ≤ Y) (hj : j ≤ k)
    (hf : ∀ i ∈ Finset.Ico a j, ∀ x, |F i x| ≤ s.grid.t (i+1)*Y) :
    ‖∑ i ∈ Finset.Ico a j, s.update i (F i)‖ ≤ (k:ℝ)*q.setup.M*Y := by
  have ht := q.setup.nonneg
  have hb (i : ℕ) (hi : i ∈ Finset.Ico a j) : ‖s.update i (F i)‖ ≤ q.setup.M*Y := by
    have hi' := s.grid.pos (i+1)
    refine (update_norm s i _ (by positivity) (hf i hi)).trans_eq ?_
    unfold priceAt
    field_simp
    ring
  calc
    _ ≤ ∑ _i ∈ Finset.Ico a j, q.setup.M*Y :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hb)
    _ = ((j-a:ℕ):ℝ)*(q.setup.M*Y) := by simp
    _ ≤ (k:ℝ)*(q.setup.M*Y) := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.sub_le j a).trans hj)) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem sweep_mask (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (U T : Op)
    (x : UnitTorus) :
    |h.maskRate j z v (U+T) x| ≤ |h.maskRate j z v U x| + crudeGain m*τ*‖T‖ := by
  have he : h.maskRate j z v (U+T) = h.maskRate j z v U + h.maskRate j z 0 T := by
    rw [h.rate_sensor hj,h.rate_sensor hj,h.rate_sensor hj,h.frozen_mask_add hj]
  rw [he,ContinuousMap.add_apply]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (h.crude_mask_bound hj z
    (by simp : ‖(0:Input)‖*s.reserve ≤ ‖T‖) le_rfl x))

/-- The restarted response depends on the forced input at the restart,
and a polynomial loss per link in an active chain. -/
theorem sweep_zone_step {q₀ : ℝ} {n : ℕ} (hj : j < k) (hk : k ≤ s.grid.k)
    (ha : a ≤ j) (hV : h.Follows z v V a k) (hY : 0 ≤ Y)
    (hU : ∀ x, |h.maskRate j z v (V a) x| ≤ τ*Y)
    (hq : ∀ i < j, diameterAt s j ≤ q₀ * diameterAt s i)
    (hp : ∀ i ∈ Finset.Ico a j, ∀ y ∈ h.feasible z q₀ n i,
      |h.maskRate i z v (V i) y| ≤ s.grid.t (i+1)*Y)
    {x : UnitTorus} (hx : x ∈ h.feasible z q₀ (n+1) j) :
    |h.maskRate j z v (V j) x| ≤ τ*(crudePriceStep m k*Y) := by
  have hc := crudeGain_nonneg m
  have ht := s.grid.pos (j+1)
  have hy := le_mul_of_one_le_left hY (crudePriceStep_one m k)
  have hj' := hj.trans_le hk
  by_cases hm : h.frozenMask j z x = 0
  · rw [h.rate_sensor hj',h.frozen_inactive _ _ _ _ _ hm,abs_zero]
    exact mul_nonneg ht.le (hY.trans hy)
  unfold feasible at hx
  rw [Spatial.Gate.zone,Set.mem_setOf] at hx
  let L := fun i => s.grid.t (i+1)*Y
  let F : ℕ → C(UnitTorus,ℝ) := fun i =>
    ⟨fun y => max (-(L i)) (min (L i) (h.maskRate i z v (V i) y)),
      continuous_const.max (continuous_const.min (h.maskRate i z v (V i)).continuous)⟩
  let T := ∑ i ∈ Finset.Ico a j, s.update i (F i)
  have hb : ‖T‖ ≤ (k:ℝ)*q.setup.M*Y := by
    apply sweep_updates hY hj.le
    intro i _ y
    have hl : 0 ≤ L i := mul_nonneg (s.grid.pos _).le hY
    exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hl) (min_le_left _ _)⟩
  rw [h.crude_mask_local hj' z v _ (V a+T) x ?_]
  · refine (h.sweep_mask hj' z v (V a) T x).trans ?_
    refine (add_le_add (hU x) (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_
    unfold crudePriceStep
    ring
  intro y hxy f hf
  have he := sub_eq_iff_eq_add'.mp (h.charges z v V hV ha hj.le)
  unfold T
  rw [he,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  apply congrArg (V a (f:H) + ·)
  refine Finset.sum_congr rfl fun i hi => update_agrees s i _ _ hf ?_
  intro u hu
  have hi' := (Finset.mem_Ico.mp hi).2
  have hr := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hi'.le) hj')
  have hd : dist u x < rangeFactor s * Real.sqrt (diameterAt s j) := by
    unfold rangeFactor diameterAt
    linarith only [hu,hxy,hr,dist_triangle u y x,Real.sqrt_pos.mpr ht]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hp i hi u (hx hm i hi' (hq i hi') u hd))
  change _ = max (-(L i)) (min (L i) _)
  rw [min_eq_right h₂,max_eq_right h₁]

theorem sweep_increment (hk : k ≤ s.grid.k) (hV : h.Follows z v V a k)
    (hY : 0 ≤ Y)
    (hU : ∀ i ∈ Finset.Ico a k, ∀ x, |h.maskRate i z v (V a) x| ≤ s.grid.t (i+1)*Y)
    {n : ℕ} (hfull : ∀ q₀ : ℝ, ∀ j < k, h.feasible z q₀ n j = Set.univ)
    (ha : a ≤ j) (hj : j ≤ k) :
    ‖V j - V a‖ ≤ (k:ℝ)*q.setup.M*((crudePriceStep m k)^n*Y) := by
  let q₀ := 1/s.startTime
  let G := crudePriceStep m k
  have hm (l : ℕ) : Y ≤ G^l*Y :=
    le_mul_of_one_le_left hY (one_le_pow₀ (crudePriceStep_one m k))
  have hs (l : ℕ) (i : ℕ) (hi : i ∈ Finset.Ico a k) (x : UnitTorus)
      (hx : x ∈ h.feasible z q₀ l i) :
      |h.maskRate i z v (V i) x| ≤ s.grid.t (i+1)*(G^l*Y) := by
    induction l generalizing i x with
    | zero =>
      rw [feasible,Spatial.Gate.zone] at hx
      exact False.elim hx
    | succ l ih =>
      rw [pow_succ',mul_assoc G]
      obtain ⟨hai,hik⟩ := Finset.mem_Ico.mp hi
      refine h.sweep_zone_step hik hk hai hV (hY.trans (hm l)) (fun x =>
        (hU i hi x).trans (mul_le_mul_of_nonneg_left (hm l) (s.grid.pos _).le)) ?_
        (fun p hp => ih p (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hp).1,
          (Finset.mem_Ico.mp hp).2.trans hik⟩)) hx
      intro p hp
      have hu := s.grid.unit (i+1) (hik.trans_le hk)
      have hh := s.grid.first (p+1) ((hp.trans hik).trans_le hk)
      change s.grid.t (i+1) ≤ 1 / s.startTime * s.grid.t (p+1)
      rw [div_mul_eq_mul_div,one_mul]
      exact hu.trans ((one_le_div s.startTime_pos).mpr hh)
  rw [h.charges z v V hV ha hj]
  refine sweep_updates (hY.trans (hm n)) hj ?_
  intro i hi x
  obtain ⟨hai,hij⟩ := Finset.mem_Ico.mp hi
  exact hs n i (Finset.mem_Ico.mpr ⟨hai,hij.trans_le hj⟩) x
    (by rw [hfull q₀ i (hij.trans_le hj)]; exact Set.mem_univ _)

end Room
end Gauge
end Critical.Shield.Method.Vary
