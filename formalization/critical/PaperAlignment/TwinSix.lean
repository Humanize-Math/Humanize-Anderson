import PaperAlignment.TwinTruncate

/-! The cutoff is removed on the centered comparison variable only.
A first or second moment of the real resolvent is never used. -/
noncomputable section
namespace Critical.Twin
open MeasureTheory ProbabilityTheory Filter Topology
set_option maxHeartbeats 650000

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : Ω → ℝ} {Y : Γ → ℝ} {D : ℝ}

omit [IsProbabilityMeasure P] in
theorem price_integral {f g b : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hb : Integrable b P) (hh : ∀ x, |f x-g x| ≤ b x) :
    |(∫ x, f x ∂P) - ∫ x, g x ∂P| ≤ ∫ x, b x ∂P := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans (integral_mono (hf.sub hg).abs hb hh)

theorem clip_tail (x y m : ℝ) :
    |clip (x-y) - (x-y)^2| ≤ 64*(|x-m|^6 + |y-m|^6) := by
  by_cases h : (x-y)^2 ≤ 1
  · rw [clip,min_eq_left h,sub_self,abs_zero]
    positivity
  have ht := le_of_not_ge h
  have hu : (x-y)^2 ≤ |x-y|^6 := by
    have hu := pow_le_pow_right₀ ht (by decide : (1:ℕ) ≤ 3)
    rw [pow_one,← pow_mul] at hu
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,sq_abs,←pow_mul]
    simpa [sq_abs] using hu
  rw [clip,min_eq_right ht,abs_of_nonpos (sub_nonpos.mpr ht)]
  refine (le_trans (by linarith only [hu] : -(1-(x-y)^2) ≤ |x-y|^6) ?_)
  have hv : |x-y| ≤ 2*max |x-m| |y-m| := by
    rw [two_mul]
    exact (abs_sub_le x m y).trans (add_le_add (le_max_left _ _)
      ((abs_sub_comm m y).trans_le (le_max_right _ _)))
  refine (pow_le_pow_left₀ (abs_nonneg _) hv 6).trans ?_
  rw [mul_pow]
  norm_num
  rcases le_total |x-m| |y-m| with h'|h'
  · rw [max_eq_right h']
    linarith only [show 0 ≤ |x-m|^6 by positivity, show 0 ≤ |y-m|^6 by positivity]
  · rw [max_eq_left h']
    linarith only [show 0 ≤ |x-m|^6 by positivity, show 0 ≤ |y-m|^6 by positivity]

theorem mean_distance (hX : MemLp X 2 P) (t : ℝ) :
    (∫ x, (t-X x)^2 ∂P) = (t-∫ x, X x ∂P)^2 + variance X P := by
  rw [variance_def' hX]
  change _ = _ + ((∫ x, X x^2 ∂P) - (∫ x, X x ∂P)^2)
  have he := (hX.integrable (by norm_num)).const_mul (2*t)
  simp_rw [sub_sq]
  have ha : Integrable (fun x => t^2-2*t*X x) P := (integrable_const _).sub he
  rw [integral_add ha hX.integrable_sq,
    integral_sub (integrable_const _) he,integral_const_mul,integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  ring

theorem truncation (hX : MemLp X 2 P)
    (h6 : Integrable (fun x => |X x - ∫ z, X z ∂P|^6) P) :
    |two P X - variance X P| ≤ 64 * ∫ x, |X x - ∫ z, X z ∂P|^6 ∂P := by
  let m := ∫ z, X z ∂P
  let M := ∫ x, |X x-m|^6 ∂P
  have h := hX.aestronglyMeasurable.aemeasurable
  have hi : Integrable (fun x => (X x-m)^2) P := (hX.sub (memLp_const m)).integrable_sq
  have hn (t : ℝ) : |row P X t - ((t-m)^2 + variance X P)| ≤ 64*(|t-m|^6+M) := by
    unfold m
    rw [←mean_distance hX]
    have hl : Integrable (fun x => (t-X x)^2) P := ((memLp_const t).sub hX).integrable_sq
    have hh := price_integral ((clip_test t).integrable h) hl
      (((integrable_const (|t-m|^6)).add h6).const_mul 64) (fun x => clip_tail t (X x) m)
    simp only [Pi.add_apply] at hh
    rw [integral_const_mul,integral_add (integrable_const _) h6] at hh
    simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using hh
  have hh := price_integral ((row_test h).integrable h)
    (hi.add (integrable_const (variance X P)))
    ((h6.add (integrable_const M)).const_mul 64) (fun x => hn (X x))
  simp only [Pi.add_apply] at hh
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_add h6 (integrable_const _)] at hh
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
  rw [show (∫ x, (X x-m)^2 ∂P) = variance X P from (variance_eq_integral h).symm] at hh
  unfold two
  rw [show (1/2:ℝ)*(∫ x, row P X (X x) ∂P)-variance X P =
    1/2*((∫ x, row P X (X x) ∂P)-(variance X P+variance X P)) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  unfold M m at hh
  linarith only [hh]

end Critical.Twin
end
