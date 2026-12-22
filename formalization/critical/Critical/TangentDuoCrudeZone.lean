import Critical.TangentDuoCrudeSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shortSensorBoundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def crudePriceStep (m : Method q.setup) (k : ℕ) :=
  1+(k:ℝ)*(q.setup.M*crudeGain m)

theorem crudePriceStep_one (m : Method q.setup) (k : ℕ) :
    1 ≤ crudePriceStep m k :=
  le_add_of_nonneg_right <| mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg q.setup.nonneg (crudeGain_nonneg m))

def crudeMask (v : Input) (z : ℕ → Ω) (U : Op) (i : ℕ) :=
  h.maskRate i z v (h.velocity v z U i)

theorem crude_history (v : Input) (z : ℕ → Ω) (U : Op) (j : ℕ) :
    h.velocity v z U j = U + ∑ i ∈ Finset.range j, s.update i (h.crudeMask v z U i) := by
  induction j with
  | zero => simp [velocity]
  | succ i ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih]
    rfl

theorem crude_history_bound {F : ℕ → C(UnitTorus,ℝ)} (hU : ‖U‖ ≤ Y) (hj : j ≤ k)
    (hf : ∀ i < j, ∀ x, |F i x| ≤ crudeGain m*s.grid.t (i+1)*Y) :
    ‖U + ∑ i ∈ Finset.range j, s.update i (F i)‖ ≤ crudePriceStep m k*Y := by
  have hh := (norm_nonneg _).trans hU
  have hc := crudeGain_nonneg m
  have ht := q.setup.nonneg
  have hb (i : ℕ) (hi : i < j) : ‖s.update i (F i)‖ ≤ q.setup.M*crudeGain m*Y := by
    have hi' := s.grid.pos (i+1)
    refine (update_norm s i _ (by positivity) (hf i hi)).trans_eq ?_
    unfold priceAt
    field_simp
    ring
  calc
    _ ≤ ‖U‖ + ∑ i ∈ Finset.range j, ‖s.update i (F i)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ Y + ∑ _i ∈ Finset.range j, q.setup.M*crudeGain m*Y :=
      add_le_add hU (Finset.sum_le_sum fun i hi => hb i (Finset.mem_range.mp hi))
    _ = Y + j*(q.setup.M*crudeGain m*Y) := by simp
    _ ≤ Y + k*(q.setup.M*crudeGain m*Y) := by gcongr
    _ = _ := by unfold crudePriceStep; ring

/-- Only responses on the testing ball of the next active level can affect
its price. Clamp the other values before applying the operator norm bound. -/
theorem crude_zone_step {q₀ : ℝ} {n : ℕ} (hj : j < k) (hk : k ≤ s.grid.k)
    (hU : ‖U‖ ≤ Y) (hv : ‖v‖*s.reserve ≤ Y)
    (hq : ∀ i < j, diameterAt s j ≤ q₀ * diameterAt s i)
    (hp : ∀ i < j, ∀ y ∈ h.feasible z q₀ n i,
      |h.crudeMask v z U i y| ≤ crudeGain m*s.grid.t (i+1)*Y)
    {x : UnitTorus} (hx : x ∈ h.feasible z q₀ (n+1) j) :
    |h.crudeMask v z U j x| ≤ crudeGain m*τ*(crudePriceStep m k*Y) := by
  have h₀ := (norm_nonneg _).trans hU
  have hc := crudeGain_nonneg m
  have ht := s.grid.pos (j+1)
  have hy := le_mul_of_one_le_left h₀ (crudePriceStep_one m k)
  have hj' := hj.trans_le hk
  by_cases hm : h.frozenMask j z x = 0
  · rw [crudeMask,h.rate_sensor hj',h.frozen_inactive _ _ _ _ _ hm,abs_zero]
    exact mul_nonneg (mul_nonneg hc ht.le) (h₀.trans hy)
  unfold feasible at hx
  rw [Spatial.Gate.zone,Set.mem_setOf] at hx
  let L := fun i => crudeGain m*s.grid.t (i+1)*Y
  let F : ℕ → C(UnitTorus,ℝ) := fun i =>
    ⟨fun y => max (-(L i)) (min (L i) (h.crudeMask v z U i y)),
      continuous_const.max (continuous_const.min (h.crudeMask v z U i).continuous)⟩
  let V := U + ∑ i ∈ Finset.range j, s.update i (F i)
  have hb : ‖V‖ ≤ crudePriceStep m k*Y := by
    apply crude_history_bound hU hj.le
    intro i _ y
    have hl : 0 ≤ L i := mul_nonneg (mul_nonneg hc (s.grid.pos _).le) h₀
    exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hl) (min_le_left _ _)⟩
  unfold crudeMask
  rw [h.crude_mask_local hj' z v _ V x ?_]
  · exact h.crude_mask_bound hj' z (hv.trans hy) hb x
  intro y hxy f hf
  unfold V
  rw [h.crude_history,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  apply congrArg (U (f:H) + ·)
  refine Finset.sum_congr rfl fun i hi => update_agrees s i _ _ hf ?_
  intro u hu
  have hi' := Finset.mem_range.mp hi
  have hr := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hi'.le) hj')
  have hd : dist u x < rangeFactor s * Real.sqrt (diameterAt s j) := by
    unfold rangeFactor diameterAt
    linarith only [hu,hxy,hr,dist_triangle u y x,Real.sqrt_pos.mpr ht]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hp i hi' u (hx hm i hi' (hq i hi') u hd))
  change _ = max (-(L i)) (min (L i) _)
  rw [min_eq_right h₂,max_eq_right h₁]

theorem crude_velocity_bound (hk : k ≤ s.grid.k)
    (hU : ‖U‖ ≤ Y) (hv : ‖v‖*s.reserve ≤ Y)
    {n : ℕ} (hfull : ∀ q₀ : ℝ, ∀ j < k, h.feasible z q₀ n j = Set.univ) :
    ‖h.velocity v z U k‖ ≤ (crudePriceStep m k)^(n+1)*Y := by
  let q₀ := 1/s.startTime
  let G := crudePriceStep m k
  have hh := (norm_nonneg _).trans hU
  have hm (l : ℕ) : Y ≤ G^l*Y :=
    le_mul_of_one_le_left hh (one_le_pow₀ (crudePriceStep_one m k))
  have hs (l : ℕ) (j : ℕ) (hj : j < k) (x : UnitTorus) (hx : x ∈ h.feasible z q₀ l j) :
      |h.crudeMask v z U j x| ≤ crudeGain m*s.grid.t (j+1)*(G^l*Y) := by
    induction l generalizing j x with
    | zero =>
      rw [feasible,Spatial.Gate.zone] at hx
      exact False.elim hx
    | succ l ih =>
      rw [pow_succ',mul_assoc G]
      refine h.crude_zone_step hj hk (hU.trans (hm l)) (hv.trans (hm l)) ?_ (fun i hi => ih i (hi.trans hj)) hx
      intro i hi
      have hu := s.grid.unit (j+1) (hj.trans_le hk)
      have hh := s.grid.first (i+1) ((hi.trans hj).trans_le hk)
      change s.grid.t (j+1) ≤ 1 / s.startTime * s.grid.t (i+1)
      rw [div_mul_eq_mul_div,one_mul]
      exact hu.trans ((one_le_div s.startTime_pos).mpr hh)
  rw [h.crude_history,pow_succ',mul_assoc (crudePriceStep m k)]
  refine crude_history_bound (hU.trans (hm n)) le_rfl ?_
  intro i hi x
  exact hs n i hi x (by rw [hfull q₀ i hi]; exact Set.mem_univ _)

end Room
end Gauge
end Critical.Shield.Method.Vary
