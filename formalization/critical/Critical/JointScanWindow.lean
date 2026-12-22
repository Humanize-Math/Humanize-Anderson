import Critical.JointScanSuffix
import Critical.AlarmTestingClock

/-! The two possible starting radii for the nonlinear error.
The price only sees O(log L) steps, also when the first or the last
arc has arbitrarily small duration. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}


def top (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) :=
  Real.log (Real.sqrt (v.stamp j))

theorem top_eq (j : ℕ) : (full v).logRadius (v.j-j+1) = top v j := rfl

theorem top_scale (j : ℕ) : Real.exp (top v j)/v.radius = v.relative j := by
  rw [top,Real.exp_log (Real.sqrt_pos.mpr (v.stamp_pos j)),Visit.relative,
    Real.sqrt_div (v.p.r.pos _).le]
  rfl

theorem top_le (j : ℕ) : Real.exp (top v j) ≤ v.radius := by
  rw [top,Real.exp_log (Real.sqrt_pos.mpr (v.stamp_pos j))]
  exact Real.sqrt_le_sqrt (v.p.r.increasing (Nat.succ_le_succ (Nat.sub_le _ _)) v.inside)

theorem top_time (j : ℕ) : radiusTime (top v j) = v.stamp j := (full v).time _

theorem top_field (h : Regular v.p) (j : ℕ) :
    (full v).field (v.j-j) (top v j) = v.effAt j := by
  funext z
  have hj : v.j-j ≤ (full v).k := Nat.sub_le _ _
  let a := Classical.choice ((full v).exists_field h hj (right_mem_Icc.mpr
    ((full v).ordered _ hj)) z)
  rw [(full v).field_eq (v.j-j) (top v j) z a,Visit.effAt,v.inverseAt_eq j (top_time j) a]

structure Base (v : Visit (law P : Measure (Space Ω)) scope) where
  p : ℕ
  prior : p ≤ v.j
  a : ℝ
  inside : a ∈ Icc ((full v).logRadius p) ((full v).logRadius (p+1))
  bottom : v.p.i.length^(-20:ℝ)*v.radius ≤ Real.exp a

namespace Base

def micro (hm : v.site.microscopic) : Base v where
  p := 0
  prior := Nat.zero_le _
  a := (full v).logRadius 0
  inside := left_mem_Icc.mpr ((full v).ordered _ (Nat.zero_le _))
  bottom := by
    rw [Track.logRadius,v.p.r.start,Real.exp_log (Real.sqrt_pos.mpr
      (show 0 < v.p.τ from (v.p.r.pos 0).trans_eq v.p.r.start))]
    exact hm

def grain (u : v.Retained) : Base v where
  p := u.k
  prior := u.prior
  a := Real.log (Real.sqrt v.cut)
  inside := ⟨Real.log_le_log (Real.sqrt_pos.mpr (v.p.r.pos _)) (Real.sqrt_le_sqrt u.start),
    Real.log_le_log (Real.sqrt_pos.mpr v.positive) (Real.sqrt_le_sqrt u.next.le)⟩
  bottom := by
    rw [Real.exp_log (Real.sqrt_pos.mpr v.positive),Visit.cut,
      Real.sqrt_sq (mul_nonneg (Real.rpow_pos_of_pos v.p.i.length_pos _).le (Real.sqrt_nonneg _))]
    exact le_rfl

variable (b : Base v)

theorem depth :
    1+|Real.log (Real.exp ((full v).logRadius b.p)/v.radius)| ≤ 20*(1+Real.log v.p.i.length) := by
  have hr := v.radius_pos
  have hL := v.p.i.length_pos
  have hi := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hL _) hr) b.bottom
  rw [Real.log_mul (Real.rpow_pos_of_pos hL _).ne' hr.ne',Real.log_rpow hL,Real.log_exp] at hi
  have hy : (full v).logRadius b.p ≤ Real.log v.radius :=
    Real.log_le_log (Real.sqrt_pos.mpr (v.p.r.pos _)) (Real.sqrt_le_sqrt
      (v.p.r.increasing (b.prior.trans (Nat.le_succ _)) v.inside))
  rw [Real.log_div (Real.exp_pos _).ne' hr.ne',Real.log_exp,abs_of_nonpos (sub_nonpos.mpr hy)]
  linarith only [hi,b.inside.2,duration (full v) (j := b.p) b.prior]

theorem segment (j : ℕ) (hj : b.p ≤ v.j-j) :
    Segment (full v) b.p (v.j-j) b.a (top v j) v.radius 20 := by
  refine ⟨hj,Nat.sub_le _ _,b.inside,right_mem_Icc.mpr
    ((full v).ordered _ (Nat.sub_le _ _)),?_,top_le _,b.depth⟩
  exact b.inside.2.trans (log_order (full v) (Nat.succ_le_succ hj)
    (Nat.succ_le_succ (Nat.sub_le _ _)))

end Base

end Critical.Shield.Alarm.OffBall.Source.Scan
