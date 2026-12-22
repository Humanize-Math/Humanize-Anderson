import Critical.AlarmFluxConstantBound
import Critical.AlarmFluxMeanLimit

/-! The terminal part of the mean equation has at most logarithmically
many smooth pieces. Point moments alone control all of them. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


def shortPrice (q : Seed.Plan β) (C n : ℝ) :=
  C*billJ n + (2/(10*q.setup.δ))^2 / (4*(β/3)*n)

def stepCost (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) :=
  ∫ x in (full v).logRadius j..(full v).logRadius (j+1), |driftError v j x|

def previousCost (v : Visit (law P : Measure (Space Ω)) scope) (k : ℕ) :=
  ∑ j ∈ Finset.range k, stepCost v j

theorem residual_cont (ho : v.p.Origin W φ L B) (hj : j ≤ v.j) :
    ContinuousOn (driftError v j) (Icc ((full v).logRadius j) ((full v).logRadius (j+1))) := by
  obtain ⟨_,⟨b⟩,_⟩ := mode_moments (full v) ho (show j ≤ (full v).k from hj)
  have hc : ContinuousOn (driftJ (full v) j)
      (Icc ((full v).logRadius j) ((full v).logRadius (j+1))) := b.mean_cont (μ := supply P)
  refine hc.sub ((meanJ_deriv (full v) ho hj).1.div
    (show ContinuousOn (fun x => 4*remaining v x) _ by unfold remaining; fun_prop) ?_)
  intro x hx
  exact (mul_pos (by norm_num : (0:ℝ)<4) (remaining_pos ho (hx.2.trans
    (Scan.log_order (full v) (Nat.succ_le_succ hj) le_rfl)))).ne'

theorem cost_nonneg (hj : j ≤ v.j) : 0 ≤ stepCost v j :=
  intervalIntegral.integral_nonneg ((full v).ordered _ hj) (fun _ _ => abs_nonneg _)

theorem step_bound (ho : v.p.Origin W φ L B) (hj : j ≤ v.j)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)),
      |driftJ (full v) j x| ≤ C * billJ v.p.i.length) :
    stepCost v j ≤ shortPrice q C v.p.i.length := by
  let r := full v
  have ht := r.ordered j hj
  have hh : 0 ≤ shortPrice q C v.p.i.length := by
    have := q.beta
    have := billJ_nonneg ho.regular.large.le
    have := v.p.i.length_pos
    unfold shortPrice
    positivity
  have hl : stepCost v j ≤
      ∫ _ in r.logRadius j..r.logRadius (j+1), shortPrice q C v.p.i.length := by
    refine intervalIntegral.integral_mono_on ht
      ((residual_cont ho hj).abs.intervalIntegrable_of_Icc ht) intervalIntegrable_const ?_
    intro x hx
    have hp := hx.2.trans (Scan.log_order r (Nat.succ_le_succ hj) le_rfl)
    refine (abs_sub _ _).trans (add_le_add (h x hx) ?_)
    rw [abs_div,abs_of_pos (mul_pos (show (0:ℝ) < 4 by norm_num) (remaining_pos ho hp)),
      mul_assoc (4:ℝ)]
    have hd := mul_pos (show (0:ℝ)<4 by norm_num) (remaining_pos ho hp)
    refine (div_le_div_of_nonneg_right (constant_bound r ho hj hx) hd.le).trans ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (by norm_num) (mul_pos (div_pos q.beta (by norm_num)) v.p.i.length_pos))
      (mul_le_mul_of_nonneg_left (remaining_lower ho hp) (by norm_num))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl
  exact hl.trans (mul_le_of_le_one_left hh (Scan.duration r hj))

theorem total_bound (ho : v.p.Origin W φ L B) (b : Scan.Base v)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ j ≤ v.j, ∀ x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)),
      |driftJ (full v) j x| ≤ C * billJ v.p.i.length) :
    driftCost v ≤ previousCost v b.p +
      Suffix.allowance 20 (stride q.setup) * (1+Real.log v.p.i.length) *
        shortPrice q C v.p.i.length := by
  have hu := ((b.segment 0 b.prior).layout (by norm_num) ho.regular.large.le).count
  have hs : 0 ≤ shortPrice q C v.p.i.length :=
    (cost_nonneg (Nat.zero_le v.j)).trans (step_bound ho (Nat.zero_le _) hc (h 0 (Nat.zero_le _)))
  change (∑ j ∈ Finset.range (v.j+1), stepCost v j) ≤ _
  rw [show v.j+1 = b.p + (v.j-b.p+1) by have := b.prior; omega,Finset.sum_range_add]
  refine add_le_add le_rfl ((Finset.sum_le_sum (g := fun _ => shortPrice q C v.p.i.length)
    (fun j hj => ?_)).trans ?_)
  · have hi : b.p + j ≤ v.j := by have := Finset.mem_range.mp hj; have := b.prior; omega
    exact step_bound ho hi hc (h _ hi)
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right hu hs

theorem short_limit (q : Seed.Plan β) (C : ℝ) :
    Tendsto (fun n : ℝ => Suffix.allowance 20 (stride q.setup) *
        (1+Real.log n)*shortPrice q C n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℝ => (1+Real.log n)*billJ n) atTop (𝓝 0) := by
    have hh := (tendsto_roughThreshold_atTop_zero 1 9).add
      (tendsto_roughThreshold_atTop_zero 1 1)
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
    simp only [roughThreshold,show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hn.le,
      billJ,amount,Increment.small,one_div,one_mul,pow_one,mul_one,Nat.cast_one,Real.sqrt_one]
    rw [Real.sqrt_eq_rpow,one_div]
    ring
  have hh : Tendsto (fun n : ℝ => (1+Real.log n)/n) atTop (𝓝 0) := by
    have h₁ := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h₂ := (isLittleO_log_rpow_rpow_atTop (1:ℝ) zero_lt_one).tendsto_div_nhds_zero
    simp only [Real.rpow_one] at h₂
    simpa only [add_div,one_div,add_zero] using h₁.add h₂
  let M := (2/(10*q.setup.δ))^2 / (4*(β/3))
  have hr := ((hl.const_mul C).add (hh.const_mul M)).const_mul (Suffix.allowance 20 (stride q.setup))
  simp only [mul_zero,add_zero] at hr
  refine hr.congr' (.of_forall fun x => ?_)
  dsimp only [M,shortPrice]
  rw [div_mul_eq_div_div]
  ring

theorem reduce_cost {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {z₁ a f : ℝ} (h : m.Profiles)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f)
    (hp : PointEstimates v f z₁ a) (b : ∀ n, Scan.Base (v n))
    (hs : Tendsto (fun n => previousCost (v n) (b n).p) atTop (𝓝 0)) :
    Tendsto (fun n => driftCost (v n)) atTop (𝓝 0) := by
  obtain ⟨K,C,N,hK,hC,hc⟩ := Mark.slow (L := L) (B := B) W φ m h hz₁ hu ha hf
  have hh := hs.add ((short_limit q C).comp hlen)
  rw [add_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg
    (fun j hj => cost_nonneg (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) ?_ hh
  filter_upwards [hlen.eventually_ge_atTop N,hp _ hK] with n hn hm
  exact total_bound (hor n) (b n) hC (fun j hj x hx =>
    hc (hor n) hn (full (v n)) j hj x hx (hm j hj x hx))

end Critical.Shield.Alarm.OffBall.Source.Mark

