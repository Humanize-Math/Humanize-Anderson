import Critical.JointPointLinear
import Critical.JointPointRaw

/-! A deterministic mesoscopic cut for each observation. The cut is
strictly before the active arc. At equality with an insertion time it
uses the post-change field, as in the original definition. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force Set

def fineTime (a : Course (Space Ω) m) (x : ℝ) :=
  Real.log (a.i.length^(-20:ℝ)*Real.exp x)

theorem fineTime_eq (a : Course (Space Ω) m) (x : ℝ) :
    Real.exp (fineTime a x) = a.i.length^(-20:ℝ)*Real.exp x :=
  Real.exp_log (mul_pos (Real.rpow_pos_of_pos a.i.length_pos _) (Real.exp_pos _))

inductive PointCut (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) : Type
  | initial (h : fineTime a x < a.r.logPoint 0)
  | mesh (k : ℕ) (hk : k < j) (hl : a.r.logPoint k ≤ fineTime a x)
      (hu : fineTime a x < a.r.logPoint (k+1))

namespace PointCut
variable {j : ℕ} {x : ℝ}

theorem before (hn : 2 ≤ a.i.length) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j) :
    fineTime a x < a.r.logPoint j := by
  have hh : (Real.exp x)^2 ≤ 2*a.r.t j := by
    rcases hj.eq_or_lt with he|hl
    · subst j
      rw [a.r.last_arc,mem_singleton_iff] at hx
      rw [hx,Mesh.logPoint,min_self,Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _)),
        Real.sq_sqrt (a.r.pos _).le]
      linarith only [a.r.pos a.r.k]
    · refine (arc_interval (a := a) hl hx).2.trans ((a.r.drift _ hl).2.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [q.setup.small]) (a.r.pos _).le
  have h₀ : a.i.length^(-20:ℝ) ≤ 1/2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [hn] : 1 ≤ a.i.length)
      (show (-20:ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg a.i.length_pos.le,Real.rpow_one,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn
  rw [← Real.exp_lt_exp,fineTime_eq,Mesh.logPoint,min_eq_left hj,
    Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _))]
  apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt (a.r.pos _).le]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg a.i.length_pos.le _) h₀ 2) (sq_nonneg _)).trans_lt ?_
  linarith only [hh,a.r.pos j]

theorem exists_cut (hn : 2 ≤ a.i.length) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j) :
    Nonempty (PointCut a j x) := by
  rcases lt_or_ge (fineTime a x) (a.r.logPoint 0) with h|h
  · exact ⟨.initial h⟩
  obtain ⟨k,hk,h₁,h₂⟩ := Seed.locate h (before hn hj hx)
  exact ⟨.mesh k hk h₁ h₂⟩

def projection (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (u v : UnitTorus) : PointCut a j x → Space Ω → ℝ
  | .initial _ => Point.eval (peeling x) (Real.exp x) u v ∘ Point.bareField W φ a.i
  | .mesh k _ _ _ => Point.linear (supply P) (courseField a k (fineTime a x))
      (peeling x) (Real.exp x) u v

def Earlier (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (rates : Contact.Rates) : Prop :=
  ∀ k < j, ∀ y ∈ a.r.arc k, LowOrders a P k y (coupling a.i.strength a.i.ε) rates

theorem exp_le (a : Course (Space Ω) m) (hx : x ∈ a.r.arc j) :
    Real.exp x ≤ 1 := by
  have h₀ := Real.exp_le_exp.mpr hx.2
  rw [Mesh.logPoint,Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _))] at h₀
  exact h₀.trans (Real.sqrt_le_one.mpr (a.r.unit _ (min_le_right _ _)))

private theorem rate_mono {c d L z : ℝ} (h : d ≤ c) (hL : 0 < L) :
    2*Real.exp (-(c*L*z^2)) ≤ 2*Real.exp (-(d*L*z^2)) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hL.le)
      (sq_nonneg _)))) (by norm_num)

theorem tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → Earlier a P j rates →
    ∀ {x}, x ∈ a.r.arc j → ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+|Real.log z|) →
    ∀ s : PointCut a j x, (supply P).real {ω | z/4 < |s.projection W φ u v ω|} ≤
      2*Real.exp (-(c*N*z^2)) := by
  obtain ⟨c,hc,h⟩ := linear_cut W φ m L B J rates hm
  obtain ⟨d,hd,h'⟩ := Point.bare_tail
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro f D hf hD
  filter_upwards [h hf hD,eventually_ge_atTop (1:ℝ)] with N hn hl
  intro a ha he j hj hs ho x hx z hz hz' u v hsep s
  subst N
  have hr := Real.exp_pos x
  have hu := exp_le a hx
  cases s with
  | initial _ =>
    exact (h' W φ a.i he.strength hr hu ((threshold hf hl).trans_le hz)
      (peeling x) rfl u v).trans (rate_mono (min_le_right c d) a.i.length_pos)
  | mesh k hk h₀ h₁ =>
    have hb : priorSafe a P k := fun i hi => hs i (hi.trans hk)
    have ht : fineTime a x ∈ a.r.arc k := ⟨h₀,h₁.le⟩
    exact (hn rfl he (hk.trans_le hj) hb ht (ho k hk _ ht) hr hu (fineTime_eq a x)
      hz hz' u v hsep (peeling x) rfl).trans (rate_mono (min_le_left c d) a.i.length_pos)

end PointCut
end Critical.Shield.Method
