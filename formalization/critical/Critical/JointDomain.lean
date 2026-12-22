import Critical.JointBernstein
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The terminal inverse maps the constant vector into the free
domain. A uniform fourth moment on finite mode sums extends to
that domain by lower semicontinuity on spatial L². -/
noncomputable section
namespace Critical.Shield.Method.Graph
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

private theorem plus (a b : ℂ) : ‖a+b‖^4 ≤ 8*‖a‖^4 + 8*‖b‖^4 := by
  have h : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2,
      sq_nonneg (‖a‖-‖b‖)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (‖a‖^2-‖b‖^2)]

private theorem partial_bound (f : UnitTorusDomain) (m : ℕ) {R : ℝ} (hr : 1 ≤ R)
    (s : Finset (Grid 4)) (hl : ∀ k ∈ s, R ≤ 1 + frequency k)
    (hu : ∀ k ∈ s, 1 + frequency k ≤ 16^(m+1)*R) :
    R^2*fourth (part f s) ≤ 180000*‖torusFreeGenerator 1 f‖^4 := by
  induction m generalizing s R with
  | zero =>
    exact (annulus f s hr hl (by simpa only [zero_add,pow_one] using hu)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  | succ m ih =>
    let p k := 1 + frequency k ≤ 16*R
    let t := s.filter p
    let v := s.filter (fun k => ¬p k)
    have ht := annulus f t hr (fun k hk => hl k (Finset.mem_filter.mp hk).1)
      (fun _ hk => (Finset.mem_filter.mp hk).2)
    have hv := ih (R := 16*R) (by linarith only [hr]) v
      (fun _ hk => (lt_of_not_ge (Finset.mem_filter.mp hk).2).le)
      (fun k hk => (hu k (Finset.mem_filter.mp hk).1).trans_eq
        (by rw [pow_succ,mul_assoc]))
    have he : part f s = part f t + part f v :=
      (Finset.sum_filter_add_sum_filter_not s p _).symm
    have hi : fourth (part f s) ≤ 8*fourth (part f t)+8*fourth (part f v) := by
      refine (integral_mono_ae (integrable f s)
        (((integrable f t).const_mul 8).add ((integrable f v).const_mul 8)) ?_).trans_eq ?_
      · filter_upwards [Lp.coeFn_add (part f t) (part f v)] with x hx
        rw [he,hx,Pi.add_apply]
        exact plus _ _
      · rw [integral_add' ((integrable f t).const_mul _) ((integrable f v).const_mul _),
          integral_const_mul,integral_const_mul]
        rfl
    linarith only [ht,hv,mul_le_mul_of_nonneg_left hi (sq_nonneg R),
      show 0 ≤ ‖torusFreeGenerator 1 f‖^4 by positivity]

def extended (f : UnitTorusL2) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖f x‖^4) ∂(volume : Measure UnitTorus)

theorem sublevel (B : ℝ≥0∞) : IsClosed (extended ⁻¹' Set.Iic B) := by
  apply IsSeqClosed.isClosed
  intro u f hu hf
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  change extended f ≤ B
  have he : (fun x => ENNReal.ofReal (‖f x‖^4)) =ᵐ[(volume : Measure UnitTorus)]
      (fun x => liminf (fun j => ENNReal.ofReal (‖u (n j) x‖^4)) atTop) :=
    hn.mono fun _ hx =>
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.norm.pow 4)).liminf_eq.symm
  rw [extended,lintegral_congr_ae he]
  refine (lintegral_liminf_le' (fun j =>
    (((Lp.stronglyMeasurable (u (n j))).norm.pow 4).aemeasurable.ennreal_ofReal))).trans ?_
  exact (liminf_le_liminf (.of_forall fun j => (show extended (u (n j)) ≤ B from
    hu (n j)))).trans_eq (tendsto_const_nhds.liminf_eq)

theorem fourth_eq (f : UnitTorusL2) : fourth f = (extended f).toReal :=
  integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity)
    ((Lp.stronglyMeasurable f).norm.pow 4).aestronglyMeasurable

theorem fourth_measurable : Measurable fourth := by
  have h : Measurable extended := measurable_of_Iic fun B => (sublevel B).measurableSet
  rw [funext fourth_eq]
  exact h.ennreal_toReal

theorem domain_fourth (f : UnitTorusDomain) :
    Integrable (fun x => ‖f.val x‖^4) (volume : Measure UnitTorus) ∧
      fourth f.val ≤ 180000*‖torusFreeGenerator 1 f‖^4 := by
  let D := 180000*‖torusFreeGenerator 1 f‖^4
  have hs : Tendsto (part f) atTop (𝓝 f.val) := by
    have h := (torusOperatorFourierBasis 1).hasSum_repr f.val
    simpa only [HasSum,part,coef,torusOperatorFourierBasis_apply] using h
  have h : extended f.val ≤ ENNReal.ofReal D := by
    apply (sublevel (ENNReal.ofReal D)).mem_of_tendsto hs
    refine .of_forall fun s => ?_
    change extended (part f s) ≤ ENNReal.ofReal D
    rw [extended,← ofReal_integral_eq_lintegral_ofReal (integrable f s)
      (.of_forall fun _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt
      (∑ k ∈ s, (1+frequency k)) (by norm_num : (1:ℝ) < 16)
    have h₀ (k : Grid 4) : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h₁ := partial_bound f m le_rfl s
      (fun k _ => le_add_of_nonneg_right (h₀ k)) (fun k hk =>
        (Finset.single_le_sum (f := fun i => 1+frequency i)
          (fun i _ => add_nonneg zero_le_one (h₀ i)) hk).trans
          (hm.le.trans (by
            rw [mul_one,pow_succ]
            exact le_mul_of_one_le_right (by positivity) (by norm_num))))
    rw [one_pow,one_mul] at h₁
    exact h₁
  refine ⟨⟨((Lp.stronglyMeasurable f.val).norm.pow 4).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => by positivity)).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [fourth_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by unfold D; positivity))

end Critical.Shield.Method.Graph
