import Critical.Escape

/-! Appendix, local positive majorants. Scalar Minkowski with a
continuous index set. The test in the dual space is formed from X.
This permits distinct conditional exceptional sets for each index. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set
open scoped ENNReal
set_option maxHeartbeats 1000000
variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {P : Measure Ω} [SFinite P] {M : Measure Λ} [SFinite M]
  {p : ℝ} {X R : Ω → ℝ} {Y : Λ → Ω → ℝ}

def moment (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) := (∫ x, X x^p ∂P)^(1/p)

omit [SFinite P] in
theorem mem {f : Ω → ℝ} (hp : 0 < p) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => f x ^ p) P) : MemLp f (ENNReal.ofReal p) P := by
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  simp only [Real.norm_of_nonneg (hn _),ENNReal.toReal_ofReal hp.le]
  exact hi

theorem minkowski {B : Λ → ℝ} (hp : 1 < p)
    (hx : Measurable X) (xn : ∀ x, 0 ≤ X x) (xi : Integrable (fun x => X x^p) P)
    (hy : Measurable (Function.uncurry Y)) (yn : ∀ l x, 0 ≤ Y l x)
    (yi : ∀ l, Integrable (fun x => Y l x ^ p) P)
    (hr : Measurable R) (rn : ∀ x, 0 ≤ R x) (ri : Integrable (fun x => R x^p) P)
    (hb : ∀ l, moment P p (Y l) ≤ B l) (bi : Integrable B M)
    (h : ∀ᵐ x ∂P, X x ≤ (∫ l, Y l x ∂M) + R x) :
    moment P p X ≤ (∫ l, B l ∂M) + moment P p R := by
  have hp0 := zero_lt_one.trans hp
  let q := Real.conjExponent p
  have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  have hq : 0 < q := by
    by_contra! hq
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.le) hq
    linarith only [this,hpq.sub_one_mul_conj,hp]
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  let G (x : Ω) := X x ^ (p-1)
  have hn (x) : 0 ≤ G x := Real.rpow_nonneg (xn x) _
  have hm : Measurable G := hx.pow_const _
  have he (x) : G x ^ q = X x ^ p := by
    unfold G
    rw [← Real.rpow_mul (xn x), hpq.sub_one_mul_conj]
  have hg : MemLp G (ENNReal.ofReal q) P := mem hq hm hn (by simp_rw [he]; exact xi)
  have hR := mem hp0 hr rn ri
  have hY (l) := mem hp0 (hy.comp (measurable_const.prodMk measurable_id) :
    Measurable (Y l)) (yn l) (yi l)
  have hG : 0 ≤ moment P q G :=
    Real.rpow_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (hn x) _)) _
  let F (z : Λ × Ω) := Y z.1 z.2 * G z.2
  have hF : Measurable F := hy.mul (hm.comp measurable_snd)
  have hbound (l) : (∫ x, F (l,x) ∂P) ≤ B l * moment P q G :=
    (integral_mul_le_Lp_mul_Lq_of_nonneg hpq (f := Y l) (g := G)
      (.of_forall (yn l)) (.of_forall hn) (hY l) hg).trans
        (mul_le_mul_of_nonneg_right (hb l) hG)
  have hi : Integrable F (M.prod P) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨.of_forall
      (fun l => (hY l).integrable_mul hg), ?_⟩
    refine (bi.mul_const (moment P q G)).mono'
      (hF.norm.aestronglyMeasurable.integral_prod_right') (.of_forall fun l => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    have hf (x) : ‖F (l,x)‖ = F (l,x) := Real.norm_of_nonneg (mul_nonneg (yn _ _) (hn _))
    simpa only [hf] using hbound l
  have hri : Integrable (fun x => R x * G x) P := hR.integrable_mul hg
  have hu : (∫ x, X x ^ p ∂P) ≤
      ((∫ l, B l ∂M) + moment P p R)*moment P q G := by
    have ht : (∫ x, X x ^ p ∂P) ≤ ∫ x, (∫ l, F (l,x) ∂M) + R x * G x ∂P := by
      refine integral_mono_ae xi (hi.integral_prod_right.add hri) ?_
      filter_upwards [h] with x hx'
      change X x ^ p ≤ (∫ l, Y l x * G x ∂M) + R x * G x
      rw [integral_mul_const,← add_mul]
      have hpow : X x ^ p = X x * G x := by
        unfold G
        have hn' : 1+(p-1) ≠ 0 := by linarith
        simpa using Real.rpow_add' (xn x) hn'
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hx' (hn x)
    rw [integral_add hi.integral_prod_right hri] at ht
    apply ht.trans
    rw [add_mul]
    apply add_le_add
    · have heq : (∫ x, ∫ l, F (l,x) ∂M ∂P) = ∫ l, ∫ x, F (l,x) ∂P ∂M :=
        (integral_integral_swap (f := fun l x => F (l,x)) hi).symm
      rw [heq, ← integral_mul_const]
      exact integral_mono hi.integral_prod_left (bi.mul_const _) hbound
    · exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq (.of_forall rn) (.of_forall hn) hR hg
  let T := ∫ x, X x^p ∂P
  have ht : 0 ≤ T := integral_nonneg fun x => Real.rpow_nonneg (xn x) _
  rcases ht.eq_or_lt with hz | hz
  · have hb' (l) : 0 ≤ B l :=
      (Real.rpow_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (yn l x) _)) _).trans (hb l)
    change T^(1/p) ≤ _
    rw [← hz,Real.zero_rpow (by positivity : (1:ℝ)/p ≠ 0)]
    exact add_nonneg (integral_nonneg hb')
      (Real.rpow_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (rn x) _)) _)
  · have hmg : moment P q G = T^(1/q) := by unfold moment; simp_rw [he]; rfl
    apply le_of_mul_le_mul_right _ (show 0 < moment P q G by rw [hmg]; exact Real.rpow_pos_of_pos hz _)
    apply le_trans _ hu
    change T^(1/p) * _ ≤ T
    rw [hmg,← Real.rpow_add hz,one_div,one_div,hpq.inv_add_inv_eq_one,Real.rpow_one]

end Critical.Majorant
