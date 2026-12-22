import Critical.AlarmThin

/-! A polynomial neighborhood of the short probe. We use radius
48 N⁴ w for the exclusion of masks between the two observations. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter Readout
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {β N τ n w : ℝ} {s : Setup β} {r : Mesh s N τ} {k l : ℕ}
    {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]


def ShortCost (s : Setup β) (N : ℝ) :=
  ∀ {τ : ℝ} (r : Mesh s N τ),
    (r.k:ℝ)*((2*(48*(N^2)^2+3)+1)^4*Real.exp (-β*N)) ≤ Real.exp (-(β/2)*N)

theorem eventually_short_cost (s : Setup β) :
    ∀ᶠ N in atTop, ShortCost s N := by
  let C := |s.loss.K| * 103^4
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(17:ℕ))
    (β/2) (half_pos s.beta)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)]
    with N hn hN
  intro τ r
  have hp := zero_lt_one.trans_le hN
  have hk := r.count.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le)
  have hc : 2*(48*(N^2)^2+3)+1 ≤ 103*N^4 := by
    linarith only [one_le_pow₀ (n := 4) hN]
  rw [Real.rpow_natCast] at hn
  have hh := mul_le_mul_of_nonneg_right hn.le (Real.exp_pos (-(β/2)*N)).le
  rw [one_mul,mul_assoc C,mul_assoc (N^17),← Real.exp_add,
    show -(β/2)*N + -(β/2)*N = -β*N by ring] at hh
  refine le_trans (mul_le_mul hk (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hc 4) (Real.exp_pos _).le) (by positivity) (by positivity)) ?_
  refine le_trans (le_of_eq ?_) hh
  unfold C
  ring

def shortSpill (μ : Measure Z) (r : Mesh s N τ) (p : Paint Z) (k l : ℕ) (w : ℝ) :=
  toMeasurable μ (spill r (fun i => ((p.masks r).cell i).event) k l 0 (N^2*w) (N^2))

omit [IsFiniteMeasure μ] in
theorem shortSpill_meas (p : Paint Z) : MeasurableSet (shortSpill μ r p k l w) :=
  measurableSet_toMeasurable _ _

theorem shortSpill_rare (p : Paint Z) (hN : 1 ≤ N) (hc : ShortCost s N)
    (hk : w^2 < r.t (k+1)) (hl : l < r.k)
    (ha : ∀ i < r.k, ∀ u, μ.real (((p.masks r).cell i).event u) ≤ Real.exp (-β*N)) :
    μ.real (shortSpill μ r p k l w) ≤ Real.exp (-(β/2)*N) := by
  rw [shortSpill,Measure.real,measure_toMeasurable]
  have hp := zero_lt_one.trans_le hN
  refine (spill_bound _ 0 hl (sq_pos_of_pos hp) (one_le_pow₀ hN) ?_
    (fun i hi => ha i (hi.trans hl)) (Real.exp_pos _).le).trans (hc r)
  intro i hi
  obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ico.mp hi
  have he := hk.le.trans (r.increasing (Nat.succ_le_succ hi₀) (hi₁.trans hl))
  exact ⟨le_rfl,mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le he) (sq_nonneg _)⟩

end Critical.Shield.Alarm
