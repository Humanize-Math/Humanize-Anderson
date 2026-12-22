import Critical.AlarmCorrection
import Critical.AlarmMassGreen

/-! The cutoff at a nearby positive matrix differs from the isotropic
cutoff by a relative multiplier. Its norm estimate is uniform in time. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point.High
open Modes Mass

variable {G : KineticMatrix} {ε t : ℝ}

private def gain (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  cutoffGreenSymbol t (massiveFrequency 1 k) *
    (matrixSymbol G k + correctionSymbol t (matrixSymbol G k))

private theorem gain_bound (hG : matrixCube G (1/8)) (he : matrixCube G ε)
    (hε : 0 ≤ ε) (ht : 0 < t) (k : Grid 4) : |gain G t k - 1| ≤ 76*ε := by
  let a := massiveFrequency 1 k
  let b := matrixSymbol G k
  let c := cutoffGreenSymbol t a
  have ha : 0 < a := massiveFrequency_pos zero_lt_one _
  have hc : 0 < c := cutoffGreenSymbol_pos ht ha
  have ht' : c ≤ t := cutoffGreenSymbol_le_time ha
  have ha' : c*a ≤ 1 := (cutoffGreenSymbol_mul_mass ha).trans_le
    (sub_le_self _ (freeHeatSymbol_pos _ _).le)
  have he' : |b-a| ≤ 4*ε*a :=
    (he.bound hε k).trans (mul_le_mul_of_nonneg_left
      (show frequency k ≤ 1 + frequency k by linarith) (by positivity))
  have hs : |correctionSymbol t b - correctionSymbol t a| ≤ 72*ε/t := by
    simpa only [Real.norm_eq_abs] using scalar_matrix hG he hε ht k
  have hh : c*(a + correctionSymbol t a) = 1 := cutoffGreenSymbol_mul_regularized ht ha
  rw [show gain G t k - 1 = c*((b-a)+(correctionSymbol t b - correctionSymbol t a)) by
      change c*(b + correctionSymbol t b) - 1 = _
      rw [← hh]
      ring,abs_mul,abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add he' hs)) hc.le).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ 4*ε)
  have h₂ := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 72*ε/t)
  rw [mul_div_cancel₀ _ ht.ne'] at h₂
  linarith only [h₁,h₂]

theorem matrix_adjust (hG : matrixCube G (1/8)) (he : matrixCube G ε)
    (hε : 0 ≤ ε) (ht : 0 < t) :
    ∃ S : UnitTorusOperator, ‖S-1‖ ≤ 76*ε ∧
      green (matrixHeat G hG) t * S = cutoffGreen 1 t zero_lt_one ht := by
  let b (k) := ((gain G t k - 1:ℝ):ℂ)
  have hc : 0 ≤ 76*ε := by positivity
  have hb (k) : ‖b k‖ ≤ 76*ε := by
    simpa only [b,Complex.norm_real,Real.norm_eq_abs] using gain_bound hG he hε ht k
  refine ⟨torusFourierMultiplier b hc hb + 1,?_,?_⟩
  · rw [add_sub_cancel_right]
    exact torusFourierMultiplier_norm_le _ _ _
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have hg : cutoffGreenSymbol t (matrixSymbol G k) * gain G t k =
      cutoffGreenSymbol t (massiveFrequency 1 k) := by
    rw [gain,mul_left_comm,cutoffGreenSymbol_mul_regularized ht (show 0 < matrixSymbol G k from (matrixHeat G hG).pos k),mul_one]
  rw [ContinuousLinearMap.mul_apply,green_repr _ ht,cutoffGreen_repr,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,map_add,
    lp.coeFn_add,Pi.add_apply,torusFourierMultiplier_repr]
  rw [show (matrixHeat G hG).ω k = matrixSymbol G k from rfl,← hg]
  simp only [b,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem adjust_limit {G : ℕ → KineticMatrix} (hG : ∀ n, matrixCube (G n) (1/8))
    (h : Tendsto G atTop (𝓝 1)) {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) :
    ∃ S : ℕ → UnitTorusOperator, Tendsto S atTop (𝓝 1) ∧
      ∀ n, green (matrixHeat (G n) (hG n)) (t n) * S n =
        cutoffGreen 1 (t n) zero_lt_one (ht n) := by
  obtain ⟨ε,hε,he⟩ := cube_error h
  choose S hs heq using fun n => matrix_adjust (hG n) (he n).2 (he n).1 (ht n)
  refine ⟨S,?_,heq⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) hs (by simpa using hε.const_mul 76)

theorem green_symm (a : RealAxis.HeatSymbol) (ht : 0 < t) (u v : UnitTorusL2) :
    ⟪green a t u,v⟫_ℂ = ⟪u,green a t v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (green a t u) v,← e.inner_map_map u (green a t v),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  dsimp only [e]
  rw [green_repr _ ht,green_repr _ ht]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal,mul_comm,mul_left_comm,mul_assoc]

end Point.High
end Critical.Shield.Alarm
