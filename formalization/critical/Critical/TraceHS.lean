import Critical.Bands

/-!
Sections 6 and 15. Spectral decomposition of the truncated column norm,
followed by geometric summation and exclusion of rare events.

The deterministic hypotheses are a projected spectral expansion, the
rank bound, the high-energy counting bound and the low-energy trace bound
(Tlow). The probability inputs are the trace expectation, the Wegner
estimate and the clipping estimate. No Hilbert--Schmidt estimate is assumed.
-/

noncomputable section

open MeasureTheory Filter Topology
namespace Critical.TraceHS

variable {N T C ξ : ℝ} {x : Fourier}

/-- `p s i` is the squared projection norm of eigenvector `i` on input
frequencies through exp(s). Counting and rank inequalities are stated on
finite subsets to allow a countably infinite spectrum without reordering. -/
structure Spectrum (N T C : ℝ) (x : Fourier) where
  eigen : ℕ → ℝ
  p : ℝ → ℕ → ℝ
  weight : ∀ s : ℝ, 1 ≤ s → ∀ i, p s i ∈ Set.Icc (0 : ℝ) 1
  rank : ∀ s : ℝ, 1 ≤ s → ∀ J : Finset ℕ, ∑ i ∈ J, p s i ≤ C * Real.exp (4*s)
  count : ∀ u : ℝ, Real.exp (6*N) ≤ u → ∀ J : Finset ℕ,
    (∀ i ∈ J, |eigen i| ≤ u) → (J.card : ℝ) ≤ C * u^2
  low : ∀ J : Finset ℕ, (∀ i ∈ J, |eigen i| ≤ Real.exp (6*N)) →
    ∑ i ∈ J, (1 + eigen i ^ 2)⁻¹ ≤ 2*T
  spectral : ∀ s : ℝ, 1 ≤ s →
    Bands.hsNorm s x ^ 2 ≤ ∑' i : ℕ, p s i / (eigen i)^2

namespace Spectrum

variable (S : Spectrum N T C x) (hN : 0 ≤ N) (hC : 0 ≤ C)

private def level (N : ℝ) (m : ℕ) := Real.exp (6*N + m)

private theorem level_ge (m : ℕ) : Real.exp (6*N) ≤ level N m :=
  Real.exp_le_exp.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))

private theorem level_square (m : ℕ) :
    level N (m+1)^2 = Real.exp 2 * level N m ^ 2 := by
  unfold level
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

private theorem low_term {a p : ℝ} (hp : p ≤ 1) (h : 0 ≤ ξ*N)
    (ha : Real.exp (-ξ*N) ≤ |a|) :
    p / a^2 ≤ 2 * Real.exp (2*ξ*N) * (1+a^2)⁻¹ := by
  have ha' : 1 ≤ Real.exp (2*ξ*N) * a^2 := by
    have hh := pow_le_pow_left₀ (Real.exp_pos _).le ha 2
    rw [sq_abs] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    exact Real.one_le_exp_iff.mpr (by linarith)
  have he : 1 ≤ Real.exp (2*ξ*N) := Real.one_le_exp_iff.mpr (by linarith)
  have h₀ : 0 < a^2 := by
    rw [← sq_abs]
    exact pow_pos ((Real.exp_pos _).trans_le ha) _
  rw [← div_eq_mul_inv, div_le_div_iff₀ h₀ (by positivity)]
  linarith only [ha', mul_le_mul_of_nonneg_right he h₀.le,
    mul_le_mul_of_nonneg_right hp (show 0 ≤ 1+a^2 by positivity)]

private theorem low_sum {s : ℝ} (hs : 1 ≤ s) (h : 0 ≤ ξ*N)
    (hgap : ∀ i, Real.exp (-ξ*N) ≤ |S.eigen i|) (hT : T ≤ Real.exp (ξ*N))
    (J : Finset ℕ) (hJ : ∀ i ∈ J, |S.eigen i| ≤ Real.exp (6*N)) :
    ∑ i ∈ J, S.p s i / (S.eigen i)^2 ≤ 4 * Real.exp (3*ξ*N) := by
  refine (Finset.sum_le_sum (fun i _ => low_term (S.weight s hs i).2 h (hgap i))).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((S.low J hJ).trans
    (mul_le_mul_of_nonneg_left hT (by norm_num))) (by positivity)).trans_eq ?_
  rw [show 3*ξ*N = 2*ξ*N + ξ*N by ring, Real.exp_add]
  ring

private theorem shell_bound {s : ℝ} (hs : 1 ≤ s) (m : ℕ) (J : Finset ℕ)
    (hlo : ∀ i ∈ J, level N m < |S.eigen i|)
    (hhi : ∀ i ∈ J, |S.eigen i| ≤ level N (m+1)) :
    ∑ i ∈ J, S.p s i / (S.eigen i)^2 ≤ C * Real.exp 2 := by
  have hp : 0 < level N m := Real.exp_pos _
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [Finset.sum_mul]
  have hu : ∀ i ∈ J, S.p s i / (S.eigen i)^2 * level N m ^ 2 ≤ 1 := by
    intro i hi
    have hh := hlo i hi
    have ha : 0 < (S.eigen i)^2 := by rw [← sq_abs]; exact pow_pos (hp.trans hh) _
    rw [div_mul_eq_mul_div, div_le_iff₀ ha, one_mul]
    refine (mul_le_of_le_one_left (sq_nonneg _) (S.weight s hs i).2).trans ?_
    rw [← sq_abs (S.eigen i)]
    exact pow_le_pow_left₀ hp.le hh.le _
  refine (Finset.sum_le_sum hu).trans ?_
  have hcount := S.count _ (level_ge _) J hhi
  rw [level_square] at hcount
  simpa [mul_assoc] using hcount

private theorem through_level {s : ℝ} (hs : 1 ≤ s) (h : 0 ≤ ξ*N)
    (hgap : ∀ i, Real.exp (-ξ*N) ≤ |S.eigen i|) (hT : T ≤ Real.exp (ξ*N)) (m : ℕ)
    (J : Finset ℕ) (hJ : ∀ i ∈ J, |S.eigen i| ≤ level N m) :
    ∑ i ∈ J, S.p s i / (S.eigen i)^2 ≤ 4 * Real.exp (3*ξ*N) + m * (C * Real.exp 2) := by
  induction m generalizing J with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact S.low_sum hs h hgap hT J (by simpa only [level, Nat.cast_zero, add_zero] using hJ)
  | succ m ih =>
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => |S.eigen i| ≤ level N m)]
    have hl := ih (J.filter fun i => |S.eigen i| ≤ level N m) (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hu := S.shell_bound hs m (J.filter fun i => ¬|S.eigen i| ≤ level N m)
      (fun _ hi => lt_of_not_ge (Finset.mem_filter.mp hi).2)
      (fun _ hi => hJ _ (Finset.mem_filter.mp hi).1)
    exact (add_le_add hl hu).trans_eq (by push_cast; ring)

include hN in
private theorem above_level {s : ℝ} (hs : 1 ≤ s) (J : Finset ℕ)
    (hJ : ∀ i ∈ J, level N ⌈2*s⌉₊ < |S.eigen i|) :
    ∑ i ∈ J, S.p s i / (S.eigen i)^2 ≤ C := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (4*s))
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (S.rank s hs J)
  intro i hi
  have ha := hJ i hi
  have hh : Real.exp (2*s) ≤ |S.eigen i| :=
    (Real.exp_le_exp.mpr (by linarith [Nat.le_ceil (2*s)]) :
      Real.exp (2*s) ≤ Real.exp (6*N+↑⌈2*s⌉₊)).trans ha.le
  have h₀ : 0 < (S.eigen i)^2 := by rw [← sq_abs]; exact pow_pos ((Real.exp_pos _).trans_le hh) _
  rw [div_mul_eq_mul_div, div_le_iff₀ h₀]
  apply mul_le_mul_of_nonneg_left _ (S.weight s hs i).1
  have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hh 2
  rw [sq_abs, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ)*(2*s) = 4*s by push_cast; ring] at hsq
  exact hsq

include hN hC in
theorem hs (hξ : 0 ≤ ξ) (hgap : ∀ i, Real.exp (-ξ*N) ≤ |S.eigen i|)
    (hT : T ≤ Real.exp (ξ*N)) :
    Bands.HS (4 + 3*C*Real.exp 2 + C) ξ N x := by
  intro s hs
  have hu (J : Finset ℕ) :
      ∑ i ∈ J, S.p s i / (S.eigen i)^2 ≤
        (4 + 3*C*Real.exp 2 + C) * (Real.exp (3*ξ*N) + s) := by
    let m := ⌈2*s⌉₊
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => |S.eigen i| ≤ level N m)]
    have hl := S.through_level hs (mul_nonneg hξ hN) hgap hT m
      (J.filter fun i => |S.eigen i| ≤ level N m) (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hh := S.above_level hN hs (J.filter fun i => ¬|S.eigen i| ≤ level N m)
      (fun _ hi => lt_of_not_ge (Finset.mem_filter.mp hi).2)
    refine (add_le_add hl hh).trans ?_
    have hm : (m : ℝ) ≤ 3*s := by
      unfold m
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*s)]
    have h₁ := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ C * Real.exp 2)
    have h₂ := mul_le_mul_of_nonneg_left hs hC
    have h₃ : 0 ≤ (3*C*Real.exp 2+C) * Real.exp (3*ξ*N) := by positivity
    linarith
  have hsum := summable_of_sum_le
    (f := fun i => S.p s i / (S.eigen i)^2)
    (fun i => div_nonneg (S.weight s hs i).1 (sq_nonneg _)) hu
  exact (S.spectral s hs).trans (le_of_tendsto hsum.hasSum (Eventually.of_forall hu))

end Spectrum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Probability of the union of the trace, spectral-gap and band failures.
`near` is the event that at least one absolute eigenvalue is below
exp(-ξ N). The exponent loss β also absorbs the factor 1/g. -/
theorem hsprob {g β a W : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hξ : 0 ≤ ξ) (hβ : 0 ≤ β) (ha : 5*β+a ≤ ξ)
    (hg : 0 < g) (hg' : g⁻¹ ≤ Real.exp (β*N))
    (X : Ω → Fourier) (tr : Ω → ℝ) (clip near : Set Ω)
    (hint : Integrable tr μ) (hnn : ∀ᵐ ω ∂μ, 0 ≤ tr ω)
    (htrace : (∫ ω, tr ω ∂μ) ≤ C * Real.exp (4*β*N))
    (hclip : μ.real clip ≤ C * Real.exp (-a*N))
    (hweg : μ.real near ≤ W * (Real.exp (-ξ*N) / g) * (∫ ω, tr ω ∂μ) + μ.real clip)
    (hdata : ∀ ω ∉ clip, ω ∉ near → ∃ S : Spectrum N (tr ω) C (X ω),
      ∀ i, Real.exp (-ξ*N) ≤ |S.eigen i|) :
    μ.real {ω | Real.exp (ξ*N) < tr ω ∨ ω ∈ near ∨
      ¬Bands.HS (4 + 3*C*Real.exp 2 + C) ξ N (X ω)} ≤
      (3*C+W*C) * Real.exp (-a*N) := by
  let E := {ω | Real.exp (ξ*N) ≤ tr ω}
  have hm : μ.real E ≤ C * Real.exp (-a*N) := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (ξ*N))
    refine (mul_meas_ge_le_integral_of_nonneg hnn hint _).trans (htrace.trans ?_)
    rw [mul_left_comm (Real.exp _), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    linarith [mul_le_mul_of_nonneg_right ha hN, mul_nonneg hβ hN]
  have hw : μ.real near ≤ W*C * Real.exp (-a*N) + C * Real.exp (-a*N) := by
    refine hweg.trans (add_le_add ?_ hclip)
    refine (mul_le_mul_of_nonneg_left htrace (by positivity)).trans ?_
    rw [div_eq_mul_inv]
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg'
        (Real.exp_pos (-ξ*N)).le) hW) (by positivity : 0 ≤ C * Real.exp (4*β*N))
    refine he.trans ?_
    calc
      _ = W*C * (Real.exp (-ξ*N) * Real.exp (β*N) * Real.exp (4*β*N)) := by ring
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by linarith only [mul_le_mul_of_nonneg_right ha hN])) (by positivity)
  have he : {ω | Real.exp (ξ*N) < tr ω ∨ ω ∈ near ∨
      ¬Bands.HS (4 + 3*C*Real.exp 2 + C) ξ N (X ω)} ⊆ E ∪ near ∪ clip := by
    intro ω hω
    by_contra hb
    simp only [Set.mem_union, not_or] at hb
    obtain ⟨S,hgap⟩ := hdata ω hb.2 hb.1.2
    have ht : tr ω ≤ Real.exp (ξ*N) := (lt_of_not_ge hb.1.1).le
    exact hω.elim (not_lt.mpr ht) fun h =>
      h.elim hb.1.2 fun hh => hh (S.hs hN hC hξ hgap ht)
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans ?_)
  linarith [measureReal_union_le (μ := μ) E near]

/-- The probability statement also applies to the actual pushforward law.
No measurability in the radius is needed. Failure is a union of open sets. -/
theorem hs_failure_open (B ξ N : ℝ) : IsOpen {x : Fourier | ¬Bands.HS B ξ N x} := by
  have he : {x : Fourier | ¬Bands.HS B ξ N x} =
      ⋃ s : ℝ, ⋃ _ : 1 ≤ s, {x : Fourier |
        B * (Real.exp (3*ξ*N) + s) < Bands.hsNorm s x ^ 2} := by
    ext x
    simp [Bands.HS]
  rw [he]
  refine isOpen_iUnion fun s => isOpen_iUnion fun _ => ?_
  exact isOpen_lt continuous_const ((Bands.project_cont s (le_refl 0)).norm.pow 2)

/-- A single enlarged constant can be used for both the probability and
the Hilbert--Schmidt norm estimate in `BandEstimates`. -/
theorem law_bound {g β a W B : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hξ : 0 ≤ ξ) (hβ : 0 ≤ β) (ha : 5*β+a ≤ ξ)
    (hg : 0 < g) (hg' : g⁻¹ ≤ Real.exp (β*N))
    (X : Ω → Fourier) (hX : Measurable X) (tr : Ω → ℝ) (clip near : Set Ω)
    (hint : Integrable tr μ) (hnn : ∀ᵐ ω ∂μ, 0 ≤ tr ω)
    (htrace : (∫ ω, tr ω ∂μ) ≤ C * Real.exp (4*β*N))
    (hclip : μ.real clip ≤ C * Real.exp (-a*N))
    (hweg : μ.real near ≤ W * (Real.exp (-ξ*N) / g) * (∫ ω, tr ω ∂μ) + μ.real clip)
    (hdata : ∀ ω ∉ clip, ω ∉ near → ∃ S : Spectrum N (tr ω) C (X ω),
      ∀ i, Real.exp (-ξ*N) ≤ |S.eigen i|)
    (hB : 4 + 3*C*Real.exp 2 + C ≤ B) (hB' : 3*C+W*C ≤ B) :
    (μ.map X).real {y | ¬Bands.HS B ξ N y} ≤ B * Real.exp (-a*N) := by
  rw [Measure.real, Measure.map_apply hX (hs_failure_open B ξ N).measurableSet]
  have h := hsprob hN hC hW hξ hβ ha hg hg' X tr clip near hint hnn htrace hclip hweg hdata
  refine le_trans (measureReal_mono ?_) (h.trans
    (mul_le_mul_of_nonneg_right hB' (Real.exp_pos _).le))
  intro ω hω
  right
  right
  intro hh
  apply hω
  intro s hs
  exact (hh s hs).trans (mul_le_mul_of_nonneg_right hB
    (add_nonneg (Real.exp_pos _).le (zero_le_one.trans hs)))

end Critical.TraceHS
