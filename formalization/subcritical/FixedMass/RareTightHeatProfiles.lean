import FixedMass.RareTightHeat
import FixedMass.RareHeatProfiles

/-! Strong output convergence for tight, weakly convergent inputs and
heat profiles that vanish at the high-frequency endpoint. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology Polynomial

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem tendsto_rareCenteredHeatPolynomial_of_tight_weak
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ n, 0 < s n) {t : ℝ}
    (ht : 0 < t) (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (p : ℝ[X]) (hp : p.eval 0 = 0)
    (u : ℕ → EuclideanRealL2) (f : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2) :
    Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusHeatPolynomial (L n) (hL₀ n) (m n) (s n) (hs₀ n) p) (u n))
      atTop (𝓝 (rareEuclideanHeatPolynomial ht p f)) := by
  unfold rareTorusHeatPolynomial rareEuclideanHeatPolynomial Polynomial.sum
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  refine tendsto_finset_sum _ fun k _ => ?_
  by_cases hk : k = 0
  · subst k
    have h₀ : p.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero p).trans hp
    simpa only [h₀,zero_smul] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : EuclideanRealL2)) atTop (𝓝 0))
  · have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let q (n : ℕ) := (k : ℝ)*s n
    have hq : Tendsto q atTop (𝓝 ((k : ℝ)*t)) := hs.const_mul (k : ℝ)
    have hq₀ (n : ℕ) : 0 < q n := mul_pos hk' (hs₀ n)
    have h := tendsto_rareCenteredHeat_strong_of_tight_weak L q hL₀ hq₀ (mul_pos hk' ht)
      hL hq u f hB hU hWeak hTight
    have hc : Tendsto (fun n => Real.exp (-(q n*m n))) atTop (𝓝 1) := by
      simpa only [mul_zero,neg_zero,Real.exp_zero,Function.comp_def] using
        (Real.continuous_exp.tendsto (-((k : ℝ)*t*0))).comp (hq.mul hm).neg
    have H := (hc.smul h).const_smul (p.coeff k)
    simp only [one_smul] at H
    rw [rareEuclideanHeatPower,dif_neg hk]
    refine H.congr' (.of_forall fun n => ?_)
    letI : Fact (0 < L n) := hL₀ n
    congr 1
    change _ = centeredTorusOperator (rareRealOperator (rareTorusMassiveHeat (m n) (q n) (hq₀ n).le)) (u n)
    rw [rareTorusMassiveHeat,show (Real.exp (-(q n*m n)) : ℂ) • torusFourierHeat (L := L n) (q n) (hq₀ n).le =
      (Real.exp (-(q n*m n)) : ℝ) • torusFourierHeat (L := L n) (q n) (hq₀ n).le from rfl,
      map_smul,centeredTorusOperator_real_smul,rareRealOperator_torusFourierHeat]

private theorem rarePolynomial_approx_zero
    (F : C(RareHeatInterval,ℝ)) (hF : F ⟨0,le_rfl,zero_le_one⟩ = 0) {d : ℝ} (hd : 0 < d) :
    ∃ p : ℝ[X], p.eval 0 = 0 ∧ ∀ x : RareHeatInterval, |p.eval (x : ℝ) - F x| ≤ d := by
  obtain ⟨q,hq⟩ := exists_polynomial_near_continuousMap 0 1 F (d/2) (half_pos hd)
  let d₀ : RareHeatInterval := ⟨0,le_rfl,zero_le_one⟩
  have hErr (x : RareHeatInterval) : |q.eval (x : ℝ) - F x| ≤ d/2 := by
    exact (ContinuousMap.norm_coe_le_norm ((q.toContinuousMapOn _) - F) x).trans hq.le
  have hZero : |q.eval (0 : ℝ)| ≤ d/2 := by
    have h := hErr d₀
    change |q.eval (0 : ℝ) - F ⟨0,le_rfl,zero_le_one⟩| ≤ d/2 at h
    simpa only [hF,sub_zero] using h
  refine ⟨q - Polynomial.C (q.eval 0),by simp,fun x => ?_⟩
  rw [Polynomial.eval_sub,Polynomial.eval_C,sub_right_comm]
  exact (abs_sub _ _).trans ((add_le_add (hErr x) hZero).trans_eq (by ring))

/-- In the weak-to-strong statement the limiting operator is the same
operator obtained by first applying the profiles to fixed inputs. -/
theorem tendsto_rareCenteredHeatProfile_of_tight_weak
    (F : C(RareHeatInterval,ℝ)) (hF : F ⟨0,le_rfl,zero_le_one⟩ = 0)
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 ≤ m n) (hs₀ : ∀ n, 0 < s n)
    {t : ℝ} (ht : 0 < t) (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (H : EuclideanRealL2 →L[ℝ] EuclideanRealL2) (f : EuclideanRealL2)
    (hH : Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusHeatProfile (L n) (hL₀ n) F (m n) (s n) (hm₀ n) (hs₀ n).le) f) atTop (𝓝 (H f)))
    (u : ℕ → EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B) (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2) :
    Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusHeatProfile (L n) (hL₀ n) F (m n) (s n) (hm₀ n) (hs₀ n).le) (u n)) atTop (𝓝 (H f)) := by
  let J (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusHeatProfile (L n) (hL₀ n) F (m n) (s n) (hm₀ n) (hs₀ n).le)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := ε / (3*(B+‖f‖+1))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hε₃ : 0 < ε/3 := by positivity
  have hdErr : d * (B+‖f‖+1) = ε/3 := by
    dsimp only [d]
    field_simp [show B+‖f‖+1 ≠ 0 by positivity]
    ring
  have hb₁ : d*B < ε/3 := by
    rw [← hdErr]
    exact mul_lt_mul_of_pos_left (by linarith only [norm_nonneg f]) hd
  have hb₂ : d*‖f‖ < ε/3 := by
    rw [← hdErr]
    exact mul_lt_mul_of_pos_left (by linarith only [hB]) hd
  obtain ⟨p,hp₀,hp⟩ := rarePolynomial_approx_zero F hF hd
  let A (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusHeatPolynomial (L n) (hL₀ n) (m n) (s n) (hs₀ n) p)
  let P := rareEuclideanHeatPolynomial ht p
  have hDist (n : ℕ) (g : EuclideanRealL2) : dist (A n g) (J n g) ≤ d * ‖g‖ := by
    letI : Fact (0 < L n) := hL₀ n
    let Q := rareTorusHeatPolynomial (L := L n) (m n) (s n) (hs₀ n) p
    let R := rareTorusHeatProfile (L := L n) F (m n) (s n) (hm₀ n) (hs₀ n).le
    change dist (rareCenteredRealize Q g) (rareCenteredRealize R g) ≤ _
    rw [dist_eq_norm,← ContinuousLinearMap.sub_apply,← map_sub]
    refine ((rareCenteredRealize (Q-R)).le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_right ((rareCenteredRealize_norm_le _).trans
      (rareTorusHeatPolynomial_sub_profile_norm_le F p hd.le (hm₀ n) (hs₀ n) hp)) (norm_nonneg _)
  have hFixed : Tendsto (fun n => A n f) atTop (𝓝 (P f)) :=
    tendsto_rareCenteredHeatPolynomial L m s hL₀ hs₀ ht hL hm hs p f
  have hHP : dist (P f) (H f) ≤ d * ‖f‖ := le_of_tendsto' (hFixed.dist hH) fun n => hDist n f
  have hMoved : Tendsto (fun n => A n (u n)) atTop (𝓝 (P f)) :=
    tendsto_rareCenteredHeatPolynomial_of_tight_weak L m s hL₀ hs₀ ht hL hm hs
      p hp₀ u f hB hU hWeak hTight
  filter_upwards [((Metric.tendsto_nhds.mp hMoved) (ε/3) hε₃)] with n hn
  have h₁ : dist (J n (u n)) (A n (u n)) ≤ d*B := by
    rw [dist_comm]
    exact (hDist n (u n)).trans (mul_le_mul_of_nonneg_left (hU n) hd.le)
  have hTri := dist_triangle (J n (u n)) (A n (u n)) (H f)
  have hTri' := dist_triangle (A n (u n)) (P f) (H f)
  change dist (J n (u n)) (H f) < ε
  linarith only [h₁,hTri,hTri',hHP,hb₁,hb₂,hn]

end FixedMass
