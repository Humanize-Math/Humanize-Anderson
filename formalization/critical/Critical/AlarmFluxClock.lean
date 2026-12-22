import Critical.AlarmFluxFactor
import Critical.AlarmFluxMeanJumps
import Critical.AlarmFluxMeanStart
import Critical.AlarmMassContinue

/-! The marked clock on a physical pre-change prefix. The normalization
uses the actual initial coupling and the logarithm of the radius. -/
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


def horizon (v : Visit (law P : Measure (Space Ω)) scope) :=
  (1 + v.p.x)*v.p.i.length

def remaining (v : Visit (law P : Measure (Space Ω)) scope) (x : ℝ) :=
  horizon v - (x-Boot.start v)

theorem horizon_pos (ho : v.p.Origin W φ L B) : 0 < horizon v :=
  mul_pos (by linarith only [q.short,(abs_le.mp ho.clock).1]) v.p.i.length_pos

theorem remaining_end (v : Visit (law P : Measure (Space Ω)) scope) :
    remaining v (Scan.top v 0) = v.site.margin * v.p.i.length := by
  have ht : 0 < v.p.τ := v.p.r.start ▸ v.p.r.pos 0
  change (1+v.p.x)*v.p.i.length -
      (Real.log (Real.sqrt (v.p.r.t (v.j+1))) - Real.log (Real.sqrt (v.p.r.t 0))) =
    (1+v.p.x-Seed.elapsed v.p.i v.p.τ (v.p.r.t (v.j+1)))*v.p.i.length
  rw [v.p.r.start, Seed.elapsed,Real.log_div (Real.sqrt_pos.mpr (v.p.r.pos _)).ne'
    (Real.sqrt_pos.mpr ht).ne',sub_mul,div_mul_cancel₀ _ v.p.i.length_pos.ne']

theorem remaining_lower (ho : v.p.Origin W φ L B) {x : ℝ} (hx : x ≤ Scan.top v 0) :
    (β/3)*v.p.i.length ≤ remaining v x := by
  refine (mul_le_mul_of_nonneg_right (ho.regular.margin v.j v.inside).1
    v.p.i.length_pos.le).trans ?_
  change v.site.margin * v.p.i.length ≤ remaining v x
  rw [← remaining_end]
  exact sub_le_sub_left (sub_le_sub_right hx _) _

theorem remaining_pos (ho : v.p.Origin W φ L B) {x : ℝ} (hx : x ≤ Scan.top v 0) :
    0 < remaining v x :=
  (mul_pos (div_pos q.beta (by norm_num)) v.p.i.length_pos).trans_le (remaining_lower ho hx)

def multiplier (v : Visit (law P : Measure (Space Ω)) scope) :=
  factor (horizon v) (Boot.start v) (Scan.top v 0)

theorem multiplier_min (ho : v.p.Origin W φ L B) : (β/6)^(1/4:ℝ) ≤ multiplier v := by
  have hn := v.p.i.length_pos
  have hp := horizon_pos ho
  have hb : horizon v ≤ 2*v.p.i.length :=
    mul_le_mul_of_nonneg_right (by linarith only [q.short,(abs_le.mp ho.clock).2]) hn.le
  change _ ≤ (remaining v (Scan.top v 0)) ^ (1/4:ℝ) / horizon v ^ (1/4:ℝ)
  rw [← Real.div_rpow (remaining_pos ho le_rfl).le hp.le]
  apply Real.rpow_le_rpow (div_nonneg q.beta.le (by norm_num)) _ (by norm_num)
  rw [le_div_iff₀ hp]
  exact ((mul_le_mul_of_nonneg_left hb (div_nonneg q.beta.le (by norm_num))).trans_eq
    (show β/6*(2*v.p.i.length) = β/3*v.p.i.length by ring)).trans (remaining_lower ho le_rfl)

def driftError (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x : ℝ) :=
  driftJ (full v) j x - meanJ (full v) j x / (4*remaining v x)

def driftCost (v : Visit (law P : Measure (Space Ω)) scope) :=
  let r := full v
  ∑ j ∈ Finset.range (v.j+1), ∫ x in r.logRadius j..r.logRadius (j+1), |driftError v j x|

theorem end_control (ho : v.p.Origin W φ L B) :
    |multiplier v * zeroMode v 0 - initialJ v| ≤ driftCost v + jumpCost (full v) := by
  let r := full v
  have hl (j : ℕ) (hj : j ≤ r.k) : r.logRadius 0 ≤ r.logRadius j :=
    Scan.log_order r (Nat.zero_le _) (Nat.le_succ_of_le hj)
  have hp (j : ℕ) (hj : j ≤ r.k) : 0 < horizon v - (r.logRadius (j+1)-r.logRadius 0) :=
    remaining_pos ho (Scan.log_order r (Nat.succ_le_succ hj) le_rfl)
  refine telescope r.logRadius (meanJ r)
    (fun j => ∫ x in r.logRadius j..r.logRadius (j+1), |driftError v j x|)
    r.k (horizon_pos ho) hl (fun j hj => hp _ hj.le) ?_
  intro j hj
  obtain ⟨hc,hd⟩ := meanJ_deriv r ho hj
  obtain ⟨_,⟨b⟩,_⟩ := mode_moments r ho hj
  exact weighted_arc (meanJ r j) (driftJ r j) (hl _ hj) (r.ordered _ hj) (hp _ hj)
    hc (b.mean_cont (μ := supply P)) hd

theorem endpoint_bound {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {A K : ℝ}
    (ho : ∀ n, (v n).p.Origin W φ L B) (h : m.Profiles) (hmv : MovingProbes m)
    (hlen : Tendsto (length v) atTop atTop) (hA : 0 ≤ A) (hb : 0 < B)
    (hs : Boot.Size W φ L B A v)
    (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hd : Tendsto (fun n => driftCost (v n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, zeroMode (v n) 0 ≤ K := by
  have hh := (initialJ_limit h hmv hlen hA hb hs).add (hd.add (jump_limit ho hmv hlen))
  rw [add_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hK)] with n hn
  have hp : 0 < (β/6)^(1/4:ℝ) := Real.rpow_pos_of_pos (div_pos q.beta (by norm_num)) _
  apply le_of_mul_le_mul_left _ hp
  refine (mul_le_mul_of_nonneg_right (multiplier_min (ho n)) (nonnegative (ho n) 0)).trans
    (le_trans ?_ (le_of_lt hn))
  linarith only [(abs_le.mp (end_control (ho n))).2]

end Critical.Shield.Alarm.OffBall.Source.Mark

