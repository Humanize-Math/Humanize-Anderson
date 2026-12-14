import PAM4D.PeriodLiftSchwartz
import PAM4D.PeriodLiftUnfold

/-! The periodized oscillatory test is a genuine bounded cell L² vector. -/

open Filter Function MeasureTheory
open scoped BigOperators ENNReal SchwartzMap

noncomputable section

namespace PAM4D

private theorem periodLiftDecay_lattice_bound {n d : ℕ} (hs : (n : ℝ) < 2 * d) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ (L : ℝ), 1 ≤ L → ∀ x : Coordinates n,
      (∑' m : Grid n, ENNReal.ofReal (periodLiftDecay d (x + gridPoint L m))) ≤ B := by
  obtain ⟨B,hB,h⟩ := normalized_shifted_lattice hs (bound := 1) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro L hL x
  let u := (-L⁻¹) • x
  have hL₀ : 0 < L := by linarith
  have hI : ∀ m : Grid n, periodLiftDecay d (x + gridPoint L m) ≤
      periodLiftDecay d (gridPoint 1 m - u) := by
    intro m
    have hscale (j : Fin n) : (x + gridPoint L m) j = L * (gridPoint 1 m - u) j := by
      simp only [u, gridPoint, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      field_simp [hL₀.ne']
      ring
    have hb : bracketSq (gridPoint 1 m - u) ≤ bracketSq (x + gridPoint L m) := by
      unfold bracketSq
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro j _
      rw [hscale, mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hL)
    have hpos : 0 < bracketSq (gridPoint 1 m - u) := by unfold bracketSq; positivity
    unfold periodLiftDecay
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos.le.trans hb)) (inv_anti₀ hpos hb) _
  refine (ENNReal.tsum_le_tsum (fun m => ENNReal.ofReal_le_ofReal (hI m))).trans ?_
  have hDecay (m : Grid n) : periodLiftDecay d (gridPoint 1 m - u) =
      (1 + ∑ j : Fin n, (gridPoint 1 m j - u j) ^ 2) ^ (-(2 * (d : ℝ)) / 2) := by
    have hpos : 0 < bracketSq (gridPoint 1 m - u) := by unfold bracketSq; positivity
    change (bracketSq (gridPoint 1 m - u))⁻¹ ^ d = bracketSq (gridPoint 1 m - u) ^ _
    rw [show -(2 * (d : ℝ)) / 2 = -(d : ℝ) by ring, Real.rpow_neg hpos.le,
      Real.rpow_natCast, inv_pow]
  simpa only [hDecay, one_pow, ENNReal.ofReal_one, one_mul] using h 1 zero_lt_one le_rfl u

theorem periodLiftUnfoldedTest_schwartz_bound {n : ℕ} (η : 𝓢(Coordinates n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ u : Coordinates n,
      Measurable (periodLiftUnfoldedTest L η u) ∧ ∀ x, ‖periodLiftUnfoldedTest L η u x‖ ≤ C := by
  let d := n + 1
  have hd : (n : ℝ) < 2*d := by
    simp only [d, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨B,hB,hgrid⟩ := periodLiftDecay_lattice_bound hd
  obtain ⟨A,hA,hBound⟩ := periodLiftSchwartz_pointwise_decay (d := d) η
  refine ⟨A * B.toReal, mul_nonneg hA ENNReal.toReal_nonneg, ?_⟩
  intro L hL u
  let D (x : Coordinates n) (m : Grid n) := periodLiftDecay d (x + gridPoint L m)
  have hD (x : Coordinates n) (m : Grid n) : 0 ≤ D x m := periodLiftDecay_nonneg _
  have hgrid' (x : Coordinates n) : (∑' m, ENNReal.ofReal (D x m)) ≤ B := hgrid L hL x
  have hDS (x : Coordinates n) : Summable (D x) := by
    simpa only [ENNReal.toReal_ofReal (hD x _)] using
      ENNReal.summable_toReal ((hgrid' x).trans_lt hB).ne
  have hDB (x : Coordinates n) : (∑' m, D x m) ≤ B.toReal := by
    have hle := ENNReal.toReal_mono hB.ne (hgrid' x)
    simpa only [← ENNReal.ofReal_tsum_of_nonneg (hD x) (hDS x),
      ENNReal.toReal_ofReal (tsum_nonneg (hD x))] using hle
  let F (m : Grid n) (x : Coordinates n) := periodLiftCharacter (-u) (x + gridPoint L m) *
    η (x + gridPoint L m)
  have hF (m : Grid n) : Continuous (F m) := by
    have hc : Continuous (periodLiftCharacter (-u)) := by
      unfold periodLiftCharacter
      fun_prop
    exact (hc.comp (continuous_id.add continuous_const)).mul
      (η.continuous.comp (continuous_id.add continuous_const))
  have hnorm (x : Coordinates n) (m : Grid n) : ‖F m x‖ ≤ A * D x m := by
    simp only [F, periodLiftCharacter, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hBound _
  have hS (x : Coordinates n) : Summable (fun m => ‖F m x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hnorm x) ((hDS x).mul_left A)
  refine ⟨?_,fun x => ?_⟩
  · refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Grid n)))
      (f := fun s x => ∑ m ∈ s, F m x)
      (fun s => Finset.measurable_sum s (fun m _ => (hF m).measurable)) (tendsto_pi_nhds.mpr ?_)
    exact fun x => (hS x).of_norm.hasSum
  · change ‖∑' m, F m x‖ ≤ _
    refine (norm_tsum_le_tsum_norm (hS x)).trans ?_
    exact ((hS x).tsum_le_tsum (hnorm x) ((hDS x).mul_left A)).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hDB x) hA)

theorem periodLiftUnfoldedTest_memLp {n : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates n, ℂ)) (u : Coordinates n) :
    MemLp (periodLiftUnfoldedTest L η u) 2 ((volume : Measure (Coordinates n)).restrict (periodCell L)) := by
  obtain ⟨C,_,hC⟩ := periodLiftUnfoldedTest_schwartz_bound η
  obtain ⟨hm,hBound⟩ := hC L hL u
  haveI : IsFiniteMeasure ((volume : Measure (Coordinates n)).restrict (periodCell L)) :=
    ⟨by rw [Measure.restrict_apply_univ, periodCell_volume (by linarith : 0 < L)]
        exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound hm.aestronglyMeasurable C (.of_forall hBound)

end PAM4D
