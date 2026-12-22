import Critical.LowProject
import FixedMass.ScreeningCorrectionKernel

/-!
# Counting at the last insertion

Time is the square of the insertion radius. On a screened scale a low
eigenvector must account for at least half the gap in the correction
trace. Above the first scale a direct kinetic estimate suffices.
-/

noncomputable section
namespace Critical.GapCount
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace FixedMass ComplexConjugate

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- B controls the microscopic perturbation. C is the trace constant for
the smoothing corrections. The gap is tested only on normalized eigenvectors
of the final operator, so positive subsequent insertions preserve it. -/
structure Data (v : LowProject.Basis) (e : ℕ → ℝ) (D δ B C : ℝ) where
  last : ℕ
  t : ℕ → ℝ
  L : ℕ → UnitTorusOperator
  positive : ∀ j, 0 < t j
  step : ∀ j < last, t (j+1) ≤ 2 * t j
  final : δ / (2 * t last) ≤ D
  mem : ∀ i, v i ∈ UnitTorusDomain
  kinetic : ∀ i, ‖torusFreeGenerator 1 ⟨v i,mem i⟩‖ ≤ 4 * (|e i| + B / t 0)
  gap : ∀ j ≤ last, ∀ i, δ / t j ≤ e i + (⟪v i, L j (v i)⟫_ℂ).re
  trace : ∀ j ≤ last, ∀ J : Finset ℕ,
    ∑ i ∈ J, (⟪v i, L j (v i)⟫_ℂ).re ≤ C * (t j)⁻¹ ^ 3

def constant (δ B C : ℝ) : ℝ :=
  max (160000 * (1 + 2*B/δ)^2) (C * (4/δ)^3)

variable {v : LowProject.Basis} {e : ℕ → ℝ} {D δ B C : ℝ}

/-- Passage from a quadratic form gap on the common domain to the
diagonal inequalities required by the counting argument. -/
theorem gap_of_form {t : ℝ} {L : UnitTorusOperator}
    {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    (mem : ∀ i, v i ∈ UnitTorusDomain)
    (eig : ∀ i, A ⟨v i,mem i⟩ = (e i : ℂ) • v i)
    (gap : ∀ f : UnitTorusDomain, δ/t * ‖(f : UnitTorusL2)‖^2 ≤
      (⟪(f : UnitTorusL2), A f⟫_ℂ).re + (⟪(f : UnitTorusL2), L (f : UnitTorusL2)⟫_ℂ).re)
    (i : ℕ) : δ/t ≤ e i + (⟪v i, L (v i)⟫_ℂ).re := by
  have h := gap ⟨v i,mem i⟩
  rw [eig, inner_smul_right] at h
  simpa only [v.orthonormal.norm_eq_one, one_pow, mul_one, inner_self_eq_norm_sq_to_K,
    Complex.ofReal_re, RCLike.ofReal_one] using h

/-- Microscopic branch. Bessel bounds the sum captured by a finite Fourier box. -/
private theorem micro {U : ℝ} (hU : 1 ≤ U)
    (mem : ∀ i, v i ∈ UnitTorusDomain) (J : Finset ℕ)
    (hk : ∀ i ∈ J, ‖torusFreeGenerator 1 ⟨v i,mem i⟩‖ ≤ 8*U) :
    (J.card:ℝ) ≤ 160000 * U^2 := by
  have hR : 16 ≤ 16*U := by linarith
  have hp : 0 < 16*U := by linarith
  have h (i : ℕ) (hi : i ∈ J) : 1/2 ≤ LowProject.projection (16*U) v i := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith only [LowProject.exterior hp.le v i (mem i),
      pow_le_pow_left₀ (norm_nonneg _) (hk i hi) 2,sq_nonneg U]
  have hs := (Finset.sum_le_sum h).trans
    ((LowProject.projection_sum (16*U) v J).trans (LowProject.modes_card hR))
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  linarith only [hs, sq_nonneg U]

namespace Data
variable (d : Data v e D δ B C)

include d

/-- Pick the last available gap above twice the target energy. -/
private theorem scale (hδ : 0 < δ) {u : ℝ} (hu : D ≤ u) (hu₀ : 0 < u)
    (h : u < δ / (2 * d.t 0)) :
    ∃ j ≤ d.last, 2*u ≤ δ / d.t j ∧ (d.t j)⁻¹ ≤ 4/δ * u := by
  have aux (k : ℕ) (hk : k ≤ d.last) (hc : δ / (2 * d.t k) ≤ u) :
      ∃ j ≤ d.last, 2*u ≤ δ / d.t j ∧ (d.t j)⁻¹ ≤ 4/δ * u := by
    induction k with
    | zero => exact (not_le_of_gt h hc).elim
    | succ k ih =>
      have hk' : k < d.last := hk
      by_cases hp : δ / (2 * d.t k) ≤ u
      · exact ih hk'.le hp
      refine ⟨k,hk'.le,?_,?_⟩
      · rw [le_div_iff₀ (d.positive _)]
        have hh := (lt_div_iff₀ (mul_pos (by norm_num) (d.positive k))).mp (lt_of_not_ge hp)
        linarith only [hh]
      · rw [← one_div, div_le_iff₀ (d.positive _), div_mul_eq_mul_div,
          div_mul_eq_mul_div, le_div_iff₀ hδ]
        have hh := (div_le_iff₀ (mul_pos (by norm_num) (d.positive _))).mp hc
        linarith only [hh,mul_le_mul_of_nonneg_left (d.step k hk') hu₀.le]
  exact aux d.last le_rfl (d.final.trans hu)

theorem count (hD : 1 ≤ D) (hδ : 0 < δ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (u : ℝ) (hu : D ≤ u) (J : Finset ℕ) (hJ : ∀ i ∈ J, |e i| ≤ u) :
    (J.card:ℝ) ≤ constant δ B C * u^2 := by
  have hu₀ := zero_lt_one.trans_le (hD.trans hu)
  by_cases hm : δ / (2 * d.t 0) ≤ u
  · have hb : B / d.t 0 ≤ (2*B/δ)*u := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (d.positive _) hδ]
      have hh := (div_le_iff₀ (mul_pos (by norm_num) (d.positive _))).mp hm
      linarith only [mul_le_mul_of_nonneg_left hh hB]
    have hU : 1 ≤ (1 + 2*B/δ)*u :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (hD.trans hu)
    have h := micro hU d.mem J fun i hi => (d.kinetic i).trans (by
      linarith only [hJ i hi,hb,hU])
    rw [mul_pow, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · obtain ⟨j,hj,hgap,hsize⟩ := d.scale hδ hu hu₀ (lt_of_not_ge hm)
    have hl (i : ℕ) (hi : i ∈ J) : u ≤ (⟪v i,d.L j (v i)⟫_ℂ).re := by
      linarith only [hgap,d.gap j hj i,(le_abs_self _).trans (hJ i hi)]
    have hs := (Finset.sum_le_sum hl).trans (d.trace j hj J)
    rw [Finset.sum_const,nsmul_eq_mul] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    apply le_of_mul_le_mul_right _ hu₀
    exact hs.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (d.positive _).le) hsize 3) hC).trans_eq (by ring))

end Data
private theorem heat_symbol {t : ℝ} (ht : 0 < t) (k : Grid 4) :
    freeHeatSymbol (t/2) (massiveFrequency 1 k) ≤
      gaussianProfile ((2 * Real.pi)^2/2) (gridPoint (Real.sqrt t) k) := by
  have hf : periodicFrequency 1 k = (2 * Real.pi) • gridPoint 1 k := by
    funext j
    simp [periodicFrequency,gridPoint,Pi.smul_apply]
  have hg : gridPoint (Real.sqrt t) k = Real.sqrt t • gridPoint 1 k := by
    funext j
    simp [gridPoint,Pi.smul_apply]
  rw [freeHeatSymbol,massiveFrequency,hf,squareSum_smul,gaussianProfile,hg,
    squareSum_smul,Real.sq_sqrt ht.le,Real.exp_le_exp]
  linarith only [ht]

/-- Summing the Fourier symbol of L gives an inverse-cubic bound in
time, equivalently an inverse-sixth-power bound in the radius. -/
private theorem symbol_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      (∑' k : Grid 4, correctionSymbol t (massiveFrequency 1 k)) ≤ C * t⁻¹ ^ 3 := by
  obtain ⟨C,hC,h⟩ := gaussianProfile_lattice_bound (a := (2 * Real.pi)^2/2) (by positivity)
  refine ⟨4*C.toReal,by positivity,?_⟩
  intro t ht ht'
  let F (k : Grid 4) := gaussianProfile ((2 * Real.pi)^2/2) (gridPoint (Real.sqrt t) k)
  have hn (k : Grid 4) : 0 ≤ F k := (Real.exp_pos _).le
  have hm : (Real.sqrt t)⁻¹ ^ 4 = t⁻¹ ^ 2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,inv_pow,Real.sq_sqrt ht.le]
  have hh : (∑' k : Grid 4, ENNReal.ofReal (F k)) ≤
      C * (1 + ENNReal.ofReal (t⁻¹ ^ 2)) := by
    simpa only [F,sub_zero,hm] using h _ (Real.sqrt_pos.mpr ht) (0 : Coordinates 4)
  have hf : C * (1 + ENNReal.ofReal (t⁻¹ ^ 2)) < ⊤ :=
    ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩)
  have hs : Summable F := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal (hh.trans_lt hf).ne
  have hb := ENNReal.toReal_mono hf.ne hh
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs, ENNReal.toReal_ofReal (tsum_nonneg hn),
    ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (sq_nonneg _)] at hb
  have hu (k : Grid 4) : correctionSymbol t (massiveFrequency 1 k) ≤ 2/t * F k :=
    (correctionSymbol_le_halfHeat ht (massiveFrequency_pos zero_lt_one _)).trans
      (mul_le_mul_of_nonneg_left (heat_symbol ht _) (by positivity))
  refine ((summable_correctionSymbol zero_lt_one ht).tsum_le_tsum hu (hs.mul_left _)).trans ?_
  rw [hs.tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2/t)).trans ?_
  have hi : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht'
  have hi' := one_le_pow₀ hi (n := 2)
  calc
    _ ≤ 2/t * (C.toReal * (t⁻¹ ^ 2 + t⁻¹ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right hi' _)
        ENNReal.toReal_nonneg) (by positivity)
    _ = _ := by ring

/-- On any finite orthonormal family the trace of the physical free
correction is bounded by the sum of its Fourier multipliers. -/
theorem diagonal_le {t : ℝ} (ht : 0 < t) (v : LowProject.Basis) (J : Finset ℕ) :
    ∑ i ∈ J, (⟪v i, freeCorrection 1 t zero_lt_one ht (v i)⟫_ℂ).re ≤
      ∑' k : Grid 4, correctionSymbol t (massiveFrequency 1 k) := by
  let E := torusOperatorFourierBasis 1
  let L := freeCorrection 1 t zero_lt_one ht
  let s (k : Grid 4) := correctionSymbol t (massiveFrequency 1 k)
  let f (i : ℕ) (k : Grid 4) := s k * ‖⟪v i,E k⟫_ℂ‖^2
  have hp (i : ℕ) : HasSum (f i) (⟪v i,L (v i)⟫_ℂ).re := by
    apply (Complex.reCLM.hasSum (E.hasSum_inner_mul_inner (v i) (L (v i)))).congr_fun
    intro k
    have hc : ⟪E k,L (v i)⟫_ℂ = (s k : ℂ) * conj ⟪v i,E k⟫_ℂ := by
      rw [inner_conj_symm, ← E.repr_apply_apply, ← E.repr_apply_apply]
      exact freeCorrection_repr zero_lt_one ht _ _
    simp only [Function.comp_apply,Complex.reCLM_apply,hc,mul_left_comm ⟪v i,E k⟫_ℂ,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re,f]
  have hs : HasSum (fun k => ∑ i ∈ J, f i k) (∑ i ∈ J, (⟪v i,L (v i)⟫_ℂ).re) :=
    hasSum_sum (fun i _ => hp i)
  refine hs.tsum_eq.ge.trans (hs.summable.tsum_le_tsum (fun k => ?_)
    (summable_correctionSymbol zero_lt_one ht))
  unfold f
  rw [← Finset.mul_sum]
  have he : (∑ i ∈ J, ‖⟪v i,E k⟫_ℂ‖^2) ≤ 1 := by
    simpa only [E.orthonormal.norm_eq_one,one_pow] using
      (v.orthonormal.sum_inner_products_le (s := J) (E k))
  exact mul_le_of_le_one_right (correctionSymbol_pos ht (massiveFrequency_pos zero_lt_one _)).le he

theorem exists_trace :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 →
      ∀ (v : LowProject.Basis) (J : Finset ℕ),
      ∑ i ∈ J, (⟪v i, freeCorrection 1 t zero_lt_one ht (v i)⟫_ℂ).re ≤ C * t⁻¹ ^ 3 := by
  obtain ⟨C,hC,h⟩ := symbol_sum
  exact ⟨C,hC,fun ht ht' v J => (diagonal_le ht v J).trans (h ht ht')⟩


end Critical.GapCount
