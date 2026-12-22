import PAM4D.UVDerivativeTests
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating the actual periodic mollifier along lifted lines
-/

open Function MeasureTheory Finset Filter Set
open scoped BigOperators Topology Classical

noncomputable section

namespace PAM4D

private theorem uvSupportTranslate_stencil_of_norm4 {L R A : ℝ} (hL : 1 ≤ L)
    {x : Coordinates 4} (hx : ‖x‖ ≤ A) {k : Grid 4} (hk : ‖x+gridPoint L k‖ ≤ R) :
    k ∈ mollifierStencil 4 (R+A) := by
  apply Fintype.mem_piFinset.mpr
  intro j
  have hR : 0 ≤ R := (norm_nonneg _).trans hk
  have hA : 0 ≤ A := (norm_nonneg _).trans hx
  have hkj : |x j+L*(k j:ℝ)| ≤ R := (pi_norm_le_iff_of_nonneg hR).mp hk j
  have hxj : |x j| ≤ A := (pi_norm_le_iff_of_nonneg hA).mp hx j
  have hh := abs_add_le (x j+L*(k j:ℝ)) (-(x j))
  rw [show x j+L*(k j:ℝ)+ -(x j) = L*(k j:ℝ) by ring,abs_mul,abs_of_nonneg (zero_le_one.trans hL),abs_neg] at hh
  have hSmall : |(k j:ℝ)| ≤ R+A := by
    calc
      _ = 1*|(k j:ℝ)| := (one_mul _).symm
      _ ≤ L*|(k j:ℝ)| := mul_le_mul_of_nonneg_right hL (abs_nonneg _)
      _ ≤ _ := hh.trans (add_le_add hkj hxj)
  have hBound := hSmall.trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
    (Int.le_ceil (R+A+1)))
  exact mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp hBound).1,by exact_mod_cast (abs_le.mp hBound).2⟩

private theorem uvTorusRealMollifier_sum_stencil4 {L R A : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    (f : Coordinates 4 → ℝ) (hf : ∀ x, R < ‖x‖ → f x = 0)
    (x : Coordinates 4) (hx : ‖x‖ ≤ A) :
    torusRealMollifier L f (torusProjection4 L x) =
      ∑ k ∈ mollifierStencil 4 (R+A), f (x+gridPoint L k) := by
  unfold torusRealMollifier
  rw [torusPeriodizedMollifier_projection]
  unfold mollifierPeriodize
  rw [tsum_eq_sum (s := mollifierStencil 4 (R+A))]
  · rw [← Complex.ofReal_sum,Complex.ofReal_re]
  · intro j hj
    change (f (x+gridPoint L j) : ℂ) = 0
    rw [hf _ (lt_of_not_ge (fun h => hj (uvSupportTranslate_stencil_of_norm4 hL hx h))),Complex.ofReal_zero]

theorem uvDerivativeCommonRadius4 {f g : Coordinates 4 → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x, R < ‖x‖ → f x = 0) ∧ (∀ x, R < ‖x‖ → g x = 0) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Coordinates 4)).mp (hf.union hg).isBounded
  refine ⟨max R 0,le_max_right _ _,fun x hx => ?_,fun x hx => ?_⟩
  · by_contra hn
    have h := hR (Or.inl (subset_closure hn) : x ∈ tsupport f ∪ tsupport g)
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact not_le_of_gt hx (h.trans (le_max_left _ _))
  · by_contra hn
    have h := hR (Or.inr (subset_closure hn) : x ∈ tsupport f ∪ tsupport g)
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact not_le_of_gt hx (h.trans (le_max_left _ _))

set_option maxHeartbeats 480000 in
/-- Directional differentiation commutes with the genuine periodization
on the four-torus. The local finite stencil avoids a formal derivative
of a choice of fundamental representative at its seams. -/
theorem torusRealMollifier_line_hasDerivAt4 {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {f : Coordinates 4 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (x v : Coordinates 4) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => torusRealMollifier L f (torusProjection4 L (x+t • v)))
      (torusRealMollifier L (fun y => fderiv ℝ f y v) (torusProjection4 L (x+t₀ • v))) t₀ := by
  let g (y : Coordinates 4) := fderiv ℝ f y v
  obtain ⟨R,hR,hF,hG⟩ := uvDerivativeCommonRadius4 hc (hc.fderiv_apply (𝕜 := ℝ) v)
  let A := ‖x‖+(|t₀|+1)*‖v‖
  let S := mollifierStencil 4 (R+A)
  have hA (t : ℝ) (ht : |t| ≤ |t₀|+1) : ‖x+t • v‖ ≤ A := by
    exact (norm_add_le _ _).trans (add_le_add_left (by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)) _)
  rw [uvTorusRealMollifier_sum_stencil4 hL g hG _ (hA t₀ (by linarith))]
  have hSum : HasDerivAt (fun t : ℝ => ∑ j ∈ S, f (x+t • v+gridPoint L j))
      (∑ j ∈ S, g (x+t₀ • v+gridPoint L j)) t₀ := by
    apply HasDerivAt.sum
    intro j _
    have hline : HasDerivAt (fun t : ℝ => x+t • v+gridPoint L j) v t₀ := by
      have h := (hasDerivAt_id t₀).smul_const v
      simpa only [id_eq,one_smul] using (h.const_add x).add_const (gridPoint L j)
    exact ((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t₀ hline
  apply hSum.congr_of_eventuallyEq
  have hclose : {t : ℝ | |t-t₀| < 1} ∈ 𝓝 t₀ := by
    simpa only [Real.dist_eq] using (Metric.ball_mem_nhds t₀ zero_lt_one : Metric.ball t₀ 1 ∈ 𝓝 t₀)
  filter_upwards [hclose] with t ht
  have ht' : |t| ≤ |t₀|+1 := by
    have h := abs_add_le (t-t₀) t₀
    rw [sub_add_cancel] at h
    exact h.trans (by linarith [show |t-t₀| < 1 from ht])
  exact uvTorusRealMollifier_sum_stencil4 hL f hF _ (hA t ht')

theorem torusRealMollifier_line_sub_hasDerivAt4 {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {f : Coordinates 4 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (x v : Coordinates 4) (y : PAMTorus L) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => torusRealMollifier L f (torusProjection4 L (x+t • v)-y))
      (torusRealMollifier L (fun z => fderiv ℝ f z v) (torusProjection4 L (x+t₀ • v)-y)) t₀ := by
  have h (t : ℝ) : torusProjection4 L (x+t • v)-y =
      torusProjection4 L ((x-torusRepresentative4 L y)+t • v) := by
    conv_lhs => rw [← torusProjection4_representative L y, ← torusProjection4_sub]
    exact congrArg (torusProjection4 L) (by abel)
  simpa only [h] using torusRealMollifier_line_hasDerivAt4 hL hf hc (x-torusRepresentative4 L y) v t₀

theorem uvRealPeriodizedMollifier_has_bound4 {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {f : Coordinates 4 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Measurable (torusRealMollifier L f) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖torusRealMollifier L f x‖ ≤ B := by
  obtain ⟨R,hR,hF,_⟩ := uvDerivativeCommonRadius4 hc hc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨torusRealMollifier_measurable hL hR hf.measurable hF,(mollifierStencil 4 R).card*B,by positivity,?_⟩
  intro x
  rw [Real.norm_eq_abs]
  exact torusRealMollifier_abs_le hL hR hF (fun z => by simpa only [Real.norm_eq_abs] using hB z) x

theorem uvMixedCovariance4_measurable {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {f g : Coordinates 4 → ℝ} (hf : Continuous f) (hcf : HasCompactSupport f)
    (hg : Continuous g) (hcg : HasCompactSupport g) : Measurable (uvMixedCovariance4 L f g) := by
  let T := PAMTorus L
  have hF := (uvRealPeriodizedMollifier_has_bound4 hL hf hcf).1
  have hG := (uvRealPeriodizedMollifier_has_bound4 hL hg hcg).1
  have hM : Measurable (fun p : T×T => torusRealMollifier L f (p.1-p.2)*torusRealMollifier L g (-p.2)) :=
    (hF.comp (measurable_fst.sub measurable_snd)).mul (hG.comp measurable_snd.neg)
  exact Complex.continuous_ofReal.measurable.comp hM.stronglyMeasurable.integral_prod_right'.measurable

theorem uvMixedCovariance4_self {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {f : Coordinates 4 → ℝ} (hf : Continuous f) (hcf : HasCompactSupport f) (x : PAMTorus L) :
    uvMixedCovariance4 L f f x = physicalUVCovariance4 L f x := by
  conv_rhs => rw [← sub_zero x]
  rw [physicalUVCovariance4_eq_integral hL hf hcf]
  simp only [zero_sub,uvMixedCovariance4]

set_option maxHeartbeats 550000 in
/-- The two translated endpoints of a Wick edge differentiate independently.
Each derivative acts on just its own mollifier test in the actual Haar
covariance, including the case where both endpoints move in one row. -/
theorem uvMixedCovariance4_twoLines_hasDerivAt {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {f g : Coordinates 4 → ℝ} (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g)
    (x z v w : Coordinates 4) (t₀ : ℝ) :
    let b (t : ℝ) := torusProjection4 L (x+t • v)-torusProjection4 L (z+t • w)
    HasDerivAt (fun t => (uvMixedCovariance4 L f g (b t)).re)
      ((uvMixedCovariance4 L (fun y => fderiv ℝ f y v) g (b t₀)).re+
        (uvMixedCovariance4 L f (fun y => fderiv ℝ g y w) (b t₀)).re) t₀ := by
  let T := PAMTorus L
  let df (y : Coordinates 4) := fderiv ℝ f y v
  let dg (y : Coordinates 4) := fderiv ℝ g y w
  let F (t : ℝ) (y : T) := torusRealMollifier L f (torusProjection4 L (x+t • v)-y)
  let G (t : ℝ) (y : T) := torusRealMollifier L g (torusProjection4 L (z+t • w)-y)
  let F' (t : ℝ) (y : T) := torusRealMollifier L df (torusProjection4 L (x+t • v)-y)
  let G' (t : ℝ) (y : T) := torusRealMollifier L dg (torusProjection4 L (z+t • w)-y)
  let H (t : ℝ) (y : T) := F t y*G t y
  let H' (t : ℝ) (y : T) := F' t y*G t y+F t y*G' t y
  have hdf : Continuous df := (hf.continuous_fderiv le_rfl).clm_apply continuous_const
  have hdg : Continuous dg := (hg.continuous_fderiv le_rfl).clm_apply continuous_const
  obtain ⟨hFm,A,hA,hAB⟩ := uvRealPeriodizedMollifier_has_bound4 hL hf.continuous hcf
  obtain ⟨hGm,B,hB,hBB⟩ := uvRealPeriodizedMollifier_has_bound4 hL hg.continuous hcg
  obtain ⟨hF'm,A',hA',hAB'⟩ := uvRealPeriodizedMollifier_has_bound4 hL hdf (hcf.fderiv_apply (𝕜 := ℝ) v)
  obtain ⟨hG'm,B',hB',hBB'⟩ := uvRealPeriodizedMollifier_has_bound4 hL hdg (hcg.fderiv_apply (𝕜 := ℝ) w)
  have hFm' (t : ℝ) : Measurable (F t) := hFm.comp (measurable_const.sub measurable_id)
  have hGm' (t : ℝ) : Measurable (G t) := hGm.comp (measurable_const.sub measurable_id)
  have hF'm' (t : ℝ) : Measurable (F' t) := hF'm.comp (measurable_const.sub measurable_id)
  have hG'm' (t : ℝ) : Measurable (G' t) := hG'm.comp (measurable_const.sub measurable_id)
  have hI {a b : T → ℝ} (ha : Measurable a) (hb : Measurable b) {A B : ℝ}
      (hB : 0 ≤ B) (hA : ∀ x, ‖a x‖ ≤ A) (hAB : ∀ x, ‖b x‖ ≤ B) :
      Integrable (fun y => a y*b y) :=
    (integrable_const (A*B)).mono' (ha.mul hb).aestronglyMeasurable (.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul (hA y) (hAB y) (norm_nonneg _) ((norm_nonneg (a y)).trans (hA y)))
  have hH (t : ℝ) : Integrable (H t) := hI (hFm' t) (hGm' t) hB (fun _ => hAB _) (fun _ => hBB _)
  have h1 : Integrable (fun y => F' t₀ y*G t₀ y) := hI (hF'm' t₀) (hGm' t₀) hB (fun _ => hAB' _) (fun _ => hBB _)
  have h2 : Integrable (fun y => F t₀ y*G' t₀ y) := hI (hFm' t₀) (hG'm' t₀) hB' (fun _ => hAB _) (fun _ => hBB' _)
  have hd (t : ℝ) (y : T) : HasDerivAt (fun s => H s y) (H' t y) t :=
    (torusRealMollifier_line_sub_hasDerivAt4 hL hf hcf x v y t).mul
      (torusRealMollifier_line_sub_hasDerivAt4 hL hg hcg z w y t)
  have hBd (t : ℝ) (y : T) : ‖H' t y‖ ≤ A'*B+A*B' := by
    unfold H'
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    exact add_le_add (mul_le_mul (hAB' _) (hBB _) (norm_nonneg _) hA')
      (mul_le_mul (hAB _) (hBB' _) (norm_nonneg _) hA)
  have HT := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0:ℝ) < 1)
    (.of_forall fun t => (hH t).aestronglyMeasurable) (hH t₀) (F' := H') (h1.add h2).aestronglyMeasurable
    (.of_forall fun y t _ => hBd t y) (integrable_const (A'*B+A*B')) (.of_forall fun y t _ => hd t y)).2
  change HasDerivAt _ (_+_) t₀
  simp_rw [uvMixedCovariance4_sub L,Complex.ofReal_re]
  rw [show (∫ y, F' t₀ y*G t₀ y) + (∫ y, F t₀ y*G' t₀ y) = ∫ y, H' t₀ y from (integral_add h1 h2).symm]
  exact HT

end PAM4D
