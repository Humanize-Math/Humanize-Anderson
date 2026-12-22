import Critical.GapSymbol
import Critical.TensorMatrix

/-! The screened correction for the frozen elliptic matrix converges
in operator norm, in observation units, to the isotropic one. This
uses the time Lipschitz bound at half the original radius squared. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {x y t s ε : ℝ} {G : KineticMatrix}

theorem scalar_compare (ht : 0 < t) (hy : 0 < y)
    (hl : y/2 ≤ x) (hb : |x-y| ≤ ε*y) :
    ‖correctionSymbol t x - correctionSymbol t y‖ ≤ 18*ε/t := by
  let c := x/y
  have hc : 1/2 ≤ c := (le_div_iff₀ hy).mpr (by linarith)
  have he : |c-1| ≤ ε := by
    rw [show c-1 = (x-y)/y by unfold c; field_simp,abs_div,abs_of_pos hy]
    exact (div_le_iff₀ hy).mpr hb
  have hε := (abs_nonneg _).trans he
  have hs : t/2 ≤ t*c := by linarith only [mul_le_mul_of_nonneg_left hc ht.le]
  have hs' := (half_pos ht).trans_le hs
  have hi := correctionSymbol_norm_sub_le hy (half_pos ht) hs (half_le_self ht.le)
  rw [Real.norm_eq_abs (t*c-t),show t*c-t = t*(c-1) by ring,abs_mul,abs_of_pos ht] at hi
  have ha : correctionSymbol t x = c*correctionSymbol (t*c) y := by
    rw [correctionSymbol,correctionSymbol,show t*c*y = t*x by unfold c; field_simp,
      ← mul_div_assoc,show c*y = x by unfold c; field_simp]
  rw [ha,show c*correctionSymbol (t*c) y - correctionSymbol t y =
    (c-1)*correctionSymbol (t*c) y + (correctionSymbol (t*c) y-correctionSymbol t y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Real.norm_eq_abs (c-1),Real.norm_eq_abs (correctionSymbol _ _),
    abs_of_pos (correctionSymbol_pos hs' hy)]
  refine (add_le_add (mul_le_mul he ((correctionSymbol_le_inv_time hs' hy).trans
      (inv_anti₀ (half_pos ht) hs))
      (correctionSymbol_pos hs' hy).le hε)
    (hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he ht.le)
      (by positivity)))).trans_eq ?_
  field_simp
  ring

theorem scalar_matrix (hG : matrixCube G (1/8)) (he : matrixCube G ε)
    (hε : 0 ≤ ε) (ht : 0 < t) (k : Grid 4) :
    ‖correctionSymbol t (matrixSymbol G k) - correctionSymbol t (massiveFrequency 1 k)‖ ≤
      72*ε/t := by
  have hh : massiveFrequency 1 k = 1+frequency k := rfl
  have hu : massiveFrequency 1 k / 2 ≤ matrixSymbol G k := by
    linarith only [hh,(abs_le.mp (hG.bound (by norm_num) k)).1]
  refine (scalar_compare ht (massiveFrequency_pos zero_lt_one k) hu
    ((he.bound hε k).trans (mul_le_mul_of_nonneg_left
      (show frequency k ≤ massiveFrequency 1 k by linarith only [hh]) (by positivity)))).trans_eq ?_
  ring


theorem corr_matrix (hG : matrixCube G (1/8)) (he : matrixCube G ε)
    (hε : 0 ≤ ε) (ht : 0 < t) :
    ‖Screen.corr (matrixHeat G hG) t - freeCorrection 1 t zero_lt_one ht‖ ≤ 72*ε/t := by
  let b (k : Grid 4) : ℂ := ↑(correctionSymbol t (matrixSymbol G k) -
    correctionSymbol t (massiveFrequency 1 k))
  have hc : 0 ≤ 72*ε/t := by positivity
  have hb (k) : ‖b k‖ ≤ 72*ε/t := by
    simpa only [b,Complex.norm_real] using scalar_matrix hG he hε ht k
  have heq : Screen.corr (matrixHeat G hG) t - freeCorrection 1 t zero_lt_one ht =
      torusFourierMultiplier b hc hb := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      torusFourierMultiplier_repr,Screen.corr_repr _ ht,freeCorrection_repr,b,
      matrixHeat,Complex.ofReal_sub,sub_mul]
  rw [heq]
  exact torusFourierMultiplier_norm_le _ _ _

theorem cube_error {G : ℕ → KineticMatrix} (h : Tendsto G atTop (𝓝 1)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, 0 ≤ e n ∧ matrixCube (G n) (e n) := by
  let f (n : ℕ) (i j : Fin 4) := |G n i j - (1:KineticMatrix) i j|
  have ht (i j : Fin 4) : Tendsto (fun n => f n i j) atTop (𝓝 0) := by
    have hc : Continuous (fun x : KineticMatrix => x i j) := by fun_prop
    simpa only [f,sub_self,abs_zero,Function.comp_def] using
      ((hc.continuousAt.tendsto.comp h).sub_const ((1:KineticMatrix) i j)).abs
  refine ⟨fun n => ∑ i, ∑ j, f n i j,?_,?_⟩
  · have hh : Tendsto (fun n => ∑ i, ∑ j, f n i j) atTop (𝓝 (∑ _i : Fin 4, ∑ _j : Fin 4, (0:ℝ))) :=
      tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ => ht i j))
    simpa using hh
  · intro n
    constructor
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    · intro i j
      refine le_trans (b := ∑ k, f n i k) (Finset.single_le_sum (f := f n i)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) ?_
      exact Finset.single_le_sum (f := fun i => ∑ j, f n i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem scaled_corr {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (h : Tendsto G atTop (𝓝 1)) {s t : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ht : ∀ n, 0 < t n)
    {τ : ℝ} (hp : 0 < τ) (hsτ : Tendsto (fun n => s n / t n) atTop (𝓝 τ)) :
    Tendsto (fun n => t n * ‖Screen.corr (matrixHeat (G n) (hg n)) (s n) -
      freeCorrection 1 (s n) zero_lt_one (hs n)‖) atTop (𝓝 0) := by
  obtain ⟨e,he,hc⟩ := cube_error h
  have hl : Tendsto (fun n => (72*e n)/(s n/t n)) atTop (𝓝 0) := by
    simpa using (he.const_mul 72).div hsτ hp.ne'
  refine squeeze_zero (fun n => mul_nonneg (ht n).le (norm_nonneg _)) (fun n => ?_) hl
  refine (mul_le_mul_of_nonneg_left (corr_matrix (hg n) (hc n).2 (hc n).1 (hs n))
    (ht n).le).trans_eq ?_
  have hi := ht n
  have hj := hs n
  field_simp
  exact mul_comm _ _

end Critical.Shield.Alarm

