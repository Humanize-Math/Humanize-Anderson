import Critical.ShortAnchorCost
import Critical.ShortAnchorChart
import Critical.ContactSeedSurvey

/-! The retained prefix of the last mesh visit contains each of the
observation radii used in the short test. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

namespace ShortPrefix

theorem deep {t : ℝ} (ht : β < t) :
    ∀ᶠ N : ℝ in atTop, Real.exp (-t*N)^2 ≤ (N^(-20:ℝ) * Real.sqrt (Real.exp (-2*β*N)))^2 := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20:ℝ) (t-β) (sub_pos.mpr ht)
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with N h hN
  change N^(20:ℝ) * Real.exp (-(t-β)*N) < 1 at h
  have hu : N^(20:ℝ) * Real.exp (-t*N) < Real.exp (-β*N) := by
    rw [← div_lt_one (Real.exp_pos _),mul_div_assoc,← Real.exp_sub]
    rwa [show -t*N- -β*N = -(t-β)*N by ring]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
  rw [Real.rpow_neg hN.le,le_inv_mul_iff₀ (by positivity),
    show Real.exp (-2*β*N) = Real.exp (-β*N)^2 by
      rw [← Real.exp_nat_mul]; push_cast; congr 1; ring,
    Real.sqrt_sq (Real.exp_pos _).le]
  exact hu.le

variable {scope : Course (Space Ω) m → Prop}
  {v : Visit (law P : Measure (Space Ω)) scope}

theorem contains (r : v.Retained) {k : ℕ} (hk : k < v.p.r.k) {w : ℝ} (hw : 0 < w)
    (hl : v.p.r.t k ≤ w^2) (hu : w^2 < v.p.r.t (k+1)) (hcut : w^2 ≤ v.cut) :
    k ≤ r.k ∧ Real.log w ∈ Icc (r.logRadius k) (r.logRadius (k+1)) := by
  have h : k ≤ r.k := by
    by_contra! h
    exact (not_lt_of_ge (((v.p.r.increasing h hk.le).trans hl).trans hcut)) r.next
  refine ⟨h,?_⟩
  rw [Visit.Retained.logRadius,if_pos h,Visit.Retained.logRadius]
  refine ⟨Real.log_le_log (Real.sqrt_pos.mpr (v.p.r.pos _)) (Real.sqrt_le_iff.mpr ⟨hw.le,hl⟩),
    Real.log_le_log hw (Real.le_sqrt_of_sq_le ?_)⟩
  split
  · exact hu.le
  · exact hcut

open Alarm.Mass.Force

theorem price_fourth {N : ℝ} (hn : 1 ≤ N) : budget N * small N^19 ≤ N^(-(17/8:ℝ)) := by
  have hp := small_pos N
  have hs := small_le hn
  have ha : allowance N ≤ 1 := Real.sqrt_le_one.mpr hs
  have hm : margin N ≤ 1 := Real.sqrt_le_one.mpr ha
  have hb : budget N ≤ 1 := by
    have hu : margin N * allowance N ≤ 1 := mul_le_one₀ hm (Real.sqrt_nonneg _) ha
    unfold budget
    linarith
  have h := zero_lt_one.trans_le hn
  refine (mul_le_of_le_one_left (by positivity) hb).trans
    ((pow_le_pow_of_le_one hp.le hs (by decide : 17 ≤ 19)).trans_eq ?_)
  rw [← Real.rpow_natCast,show (↑(17:ℕ):ℝ) = 8*((17:ℝ)/8) by norm_num,
    Real.rpow_mul hp.le,show (8:ℝ) = (↑(8:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    small_eight h,Real.inv_rpow h.le,Real.rpow_neg h.le]

end ShortPrefix
end Critical.Shield.Method
