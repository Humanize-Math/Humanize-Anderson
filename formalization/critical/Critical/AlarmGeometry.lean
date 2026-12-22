import Critical.AlarmAgreement
import Critical.AlarmTesting

/-! Scale comparisons for the actual grid. The input radius includes
all prior masks and both mollifiers. The constants can be fixed before
choosing the final observation time and the anisotropic matrix. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Method

variable {β L N B n C S A w α : ℝ} {s : Setup β}
  {φ : UnitTorusMollifier} {i : Cutoff} {m : Method s} {r : Mesh s N (micro L B i)}

def footprint (m : Method s) (r : Mesh s N (micro L B i)) (n S w : ℝ) (j : ℕ) :=
  S*i.length*w + w + m.cellRadius r n j

theorem reach_bound (hl : 0 ≤ L) (hb : 0 < B) (hn : 1 ≤ n) (hu : n ≤ i.length)
    {j : ℕ} (hj : j < r.k) (hw : 0 < w) (ht : r.t j ≤ w^2)
    (hc : S+2+m.separation φ L B ≤ C) :
    footprint m r n S w j + w + m.padding φ i r j ≤ C*i.length*w := by
  have hh : Real.sqrt (r.t (j+1)) ≤ 2*w := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine (r.drift _ hj).2.trans ?_
    have h := mul_le_mul_of_nonneg_right s.small (r.pos j).le
    linarith only [h,ht,r.pos j]
  have hs := m.separation_pos φ L B
  have hn' := zero_le_one.trans hn
  have ha := (m.separation_bound φ i r hl hb hn j hj).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu hs.le) hh (Real.sqrt_nonneg _)
      (mul_nonneg hs.le (hn'.trans hu)))
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hn'.trans hu)) hw.le
  unfold footprint
  linarith only [ha,he,mul_le_mul_of_nonneg_right (hn.trans hu) hw.le]

theorem within_footprint (hn : 1 ≤ n) {j : ℕ} (hj : j < r.k) (hw : 0 < w)
    {x z : UnitTorus} (hx : x ∈ testing (w/2) z) :
    testing (S*i.length*w + m.cost r n j) x ⊆ testing (footprint m r n S w j) z := by
  have hp := zero_lt_one.trans_le hn
  have ht := Real.sqrt_pos.mpr (r.pos (j+1))
  have ha := ht.le.trans (m.reach_large hn ht)
  have hc : m.cost r n j ≤ m.cellRadius r n j := by
    refine le_trans (le_add_of_nonneg_right ha) ?_
    rw [← m.cost_step,cellRadius,add_mul,one_mul]
    exact (m.cost_bound r hp _ hj).trans (le_add_of_nonneg_right ht.le)
  intro y hy
  change dist x z ≤ w/2 at hx
  change dist y x ≤ S*i.length*w + m.cost r n j at hy
  change dist y z ≤ S*i.length*w+w+m.cellRadius r n j
  linarith only [dist_triangle y x z,hx,hy,hc,hw]

theorem cell_cost (hL : 1 ≤ n) (hw : 0 < w) (hS : 0 < S) (hA : 0 ≤ A)
    (hc : A*2^4*(2*(2*S+3))^4 + 1 ≤ C) :
    A*w⁻¹^6*(2*w)^4*(2*((2*S+2)*n*w+w))^4 + w^2*n^(-60:ℝ) ≤ C*w^2*n^4 := by
  have hp := zero_lt_one.trans_le hL
  have he : 2*((2*S+2)*n*w+w) ≤ 2*(2*S+3)*n*w := by
    linarith only [mul_le_mul_of_nonneg_right hL hw.le]
  have hk : n^(-60:ℝ) ≤ n^4 :=
    (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)).trans (one_le_pow₀ hL)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) he 4) (by positivity : 0 ≤ A*w⁻¹^6*(2*w)^4))
      (mul_le_mul_of_nonneg_left hk (sq_nonneg _))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hc (sq_nonneg _)) (by positivity : 0 ≤ n^4))
  field_simp
  ring

theorem coarse_scales (s : Setup β) (hα : 0 < α) :
    ∀ᶠ n : ℝ in atTop, ∀ {w : ℝ}, 0 < w → w ≤ Real.exp (-(β/2*n)) →
      w ≤ 1 ∧ 2*Real.pi*w ≤ 1 ∧ 4*α*w^2 ≤ 1 ∧ s.potential ≤ Real.exp (6*n) := by
  have ht : Tendsto (fun n : ℝ => Real.exp (-(β/2*n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (half_pos s.beta)))
  have hh := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < (6:ℝ) by norm_num))
  have h₁ := ht.const_mul (2*Real.pi)
  have h₂ := (ht.pow 2).const_mul (4*α)
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at h₁ h₂
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    h₁.eventually (gt_mem_nhds zero_lt_one),h₂.eventually (gt_mem_nhds zero_lt_one),
    hh.eventually (eventually_ge_atTop s.potential)] with n hu h₃ h₄ h₅
  intro w hw he
  exact ⟨he.trans hu.le,(mul_le_mul_of_nonneg_left he (by positivity)).trans h₃.le,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le he 2) (by positivity)).trans h₄.le,h₅⟩

theorem fine_scales (hl : 0 ≤ L) (hb : 0 < B) (hi : N ≤ i.length)
    (hu : i.length ≤ 2*N) (ht : 8*(L+B+1)+2 ≤ N)
    (hs : s.potential ≤ Real.exp (6*i.length)) (hw : 0 < w)
    (he : micro L B i ≤ w^2) :
    Real.exp (-3*i.length) ≤ w ∧ s.potential/micro L B i ≤ Real.exp (12*i.length) := by
  have hh : Real.exp (-6*i.length) ≤ micro L B i :=
    (Real.exp_le_exp.mpr (by linarith only [hi] : -6*i.length ≤ -6*N)).trans
      (micro_bottom hl hb ht hu)
  constructor
  · have hh' : Real.exp (-3*i.length)^2 ≤ w^2 := by
      rw [sq,← Real.exp_add,show -3*i.length + -3*i.length = -6*i.length by ring]
      exact hh.trans he
    exact le_of_sq_le_sq hh' hw.le
  · rw [div_le_iff₀ (micro_pos hl hb i)]
    refine hs.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh
      (Real.exp_pos (12*i.length)).le))
    rw [← Real.exp_add]
    congr 1
    ring

end Critical.Shield.Alarm
