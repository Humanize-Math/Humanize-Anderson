import Critical.TensorMatrix

/-! Relative comparison of massive Green symbols. Monotonicity
holds in opposite directions before and after multiplication by
the frequency, uniformly in the cutoff time. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}

theorem heat_time (ha : 0 < a) (τ : ℝ) :
    (∫ s in (0:ℝ)..τ, freeHeatSymbol s a) = cutoffGreenSymbol τ a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => cutoffGreenSymbol s a) (fun _ _ => hasDerivAt_cutoffGreenSymbol ha)
    (Continuous.intervalIntegrable (by unfold freeHeatSymbol;fun_prop) _ _)]
  simp [cutoffGreenSymbol,freeHeatSymbol]

theorem ordered (ht : 0 < τ) (ha : 0 < a) (he : a ≤ b) :
    cutoffGreenSymbol τ b ≤ cutoffGreenSymbol τ a ∧
      cutoffGreenSymbol τ a * a ≤ cutoffGreenSymbol τ b * b := by
  have hb := ha.trans_le he
  have hh (s : ℝ) (hs : 0 ≤ s) : freeHeatSymbol s b ≤ freeHeatSymbol s a :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hs))
  constructor
  · rw [← heat_time ha,← heat_time hb]
    apply intervalIntegral.integral_mono_on ht.le
    · exact Continuous.intervalIntegrable (by unfold freeHeatSymbol;fun_prop) _ _
    · exact Continuous.intervalIntegrable (by unfold freeHeatSymbol;fun_prop) _ _
    exact fun s hs => hh s hs.1
  rw [cutoffGreenSymbol_mul_mass ha,cutoffGreenSymbol_mul_mass hb]
  exact sub_le_sub_left (hh τ ht.le) _

theorem green_relative (ht : 0 < τ) (ha : 0 < a) (hb : 0 < b) :
    |cutoffGreenSymbol τ a - cutoffGreenSymbol τ b| * a ≤
      |a-b| * cutoffGreenSymbol τ b := by
  rcases le_total a b with h | h
  · obtain ⟨hl,hu⟩ := ordered ht ha h
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hu]
  obtain ⟨hl,hu⟩ := ordered ht hb h
  rw [abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [hu]

theorem green_square (ht : 0 < τ) (hb : 0 < b) (hu : η ≤ 1/8)
    (he : |a-b| ≤ 4*η*b) :
    |cutoffGreenSymbol τ a ^ 2 - cutoffGreenSymbol τ b ^ 2| ≤
      24*η*cutoffGreenSymbol τ b ^ 2 := by
  have h₀ : b/2 ≤ a := by
    linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_right hu hb.le]
  have ha := (half_pos hb).trans_le h₀
  have hl := cutoffGreenSymbol_pos ht ha
  have hr := cutoffGreenSymbol_pos ht hb
  have hh : |cutoffGreenSymbol τ a - cutoffGreenSymbol τ b| ≤ 8*η*cutoffGreenSymbol τ b := by
    refine le_of_mul_le_mul_right ?_ (half_pos hb)
    refine (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)).trans
      ((green_relative ht ha hb).trans ?_)
    exact (mul_le_mul_of_nonneg_right he hr.le).trans_eq (by ring)
  have hc : cutoffGreenSymbol τ a + cutoffGreenSymbol τ b ≤ 3*cutoffGreenSymbol τ b := by
    linarith only [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right hu hr.le]
  rw [sq_sub_sq]
  rw [abs_mul,abs_of_pos (add_pos hl hr)]
  exact (mul_le_mul hc hh (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Critical.TwoLoop.Return
