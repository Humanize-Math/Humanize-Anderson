import PaperAlignment.FormSafety

/-! Compact exhaustion in observation units. All mesh cells meeting
a ball of radius M enter the sum. The estimates hold before taking
any limits of their suprema. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
open Classical Scan Mass Mass.Force

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {L B σ : ℝ}
variable {v : ℕ → Visit (supply P) scope} {hσ : 0 < σ} {ω : ℕ → Space Ω} {M : ℝ}

def inBall (u : Visit (supply P) scope) (d : ℕ) (M : ℝ) :=
  Finset.univ.filter (fun i => dist u.site.z ((grid u d).center i) ≤
    M*u.radius + width u d)

def energy (u : Visit (supply P) scope) (hσ : 0 < σ) (d : ℕ) (M : ℝ) (z : Space Ω) :=
  ∑ i ∈ inBall u d M, peak u d hσ i z ^ 2

def CompactEnergy (v : ℕ → Visit (supply P) scope) (hσ : 0 < σ) (ω : ℕ → Space Ω) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (M : ℝ), 1 ≤ M → ∀ᶠ n in atTop,
    energy (v n) hσ d M (ω n) ≤ K * (1+(d:ℝ)+Real.log (2+M))^5

def span (d : ℕ) (M : ℝ) := d+⌈Real.log (2+M)⌉₊

theorem inBall_subset (u : Visit (supply P) scope) (d : ℕ) (hm : 1 ≤ M) :
    inBall u d M ⊆ cells u d (span d M) := by
  have hw := width_pos u d
  have hm' := zero_le_one.trans hm
  have ht : u.radius ≤ Real.exp (d:ℝ) * width u d := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Visit.radius,Real.sq_sqrt (show 0 ≤ u.time from (u.p.r.pos _).le),mul_pow,width,
      Real.sq_sqrt (u.stamp_pos d).le,← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    exact stamp_bound u d
  have ha : Real.exp (d:ℝ) * (2+M) ≤ Real.exp (span d M : ℝ) := by
    rw [span,Nat.cast_add,Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact (Real.log_le_iff_le_exp (by positivity : 0 < 2+M)).mp (Nat.le_ceil _)
  have he : width u d ≤ Real.exp (d:ℝ)*width u d :=
    le_mul_of_one_le_left hw.le (Real.one_le_exp (Nat.cast_nonneg d))
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Metric.mem_ball.mpr ?_⟩
  apply lt_of_le_of_lt (Finset.mem_filter.mp hi).2
  linarith only [mul_le_mul_of_nonneg_right ha hw.le,hw,he,mul_le_mul_of_nonneg_left ht hm']

theorem compact (h : Geometric v hσ ω) : CompactEnergy v hσ ω := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨9*3^4+K*5^5,by positivity,?_⟩
  intro d M hm
  have h₀ : 0 ≤ Real.log (2+M) := Real.log_nonneg (by linarith)
  have ha : 1 ≤ 1+(d:ℝ)+Real.log (2+M) := by linarith only [h₀,Nat.cast_nonneg (α := ℝ) d]
  have hc : 1+4*(span d M:ℝ) ≤ 5*(1+(d:ℝ)+Real.log (2+M)) := by
    rw [span,Nat.cast_add]
    linarith only [Nat.ceil_lt_add_one h₀,h₀,Nat.cast_nonneg (α := ℝ) d]
  filter_upwards [hh d (span d M)] with n hn
  refine (Finset.sum_le_sum_of_subset_of_nonneg (inBall_subset (v n) d hm)
    (fun _ _ _ => sq_nonneg _)).trans (hn.trans ?_)
  rw [add_mul _ (K*5^5),mul_assoc K,← mul_pow]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ ha))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) hK)

end Critical.Shield.Alarm.OffBall.Source.Rows