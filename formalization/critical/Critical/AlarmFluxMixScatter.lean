import Critical.AlarmFluxMixSpatial
import FixedMass.PhysicalMarkedProbeMass

/-! Fluctuations of an average under a residual heat probability
are small at the ratio of the two radii squared. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance AlarmFluxMixScatterInstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance AlarmFluxMixScatterInstTopo : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance AlarmFluxMixScatterInstIsPr : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {F : Z → UnitTorus → ℂ} {M E D α w A : ℝ}

theorem rms_abs (hA : 0 < A) {X : Z → ℂ} (h : CBound X M)
    (hi : (∫ z, ‖X z‖^2 ∂μ) ≤ A^2) :
    (∫ z, ‖X z‖ ∂μ) ≤ A := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
  have he := square_int (μ := μ) h
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    (he.add (integrable_const (A^2))) (.of_forall ?_)).trans ?_
  · intro z
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (‖X z‖-A)]
  rw [integral_add' he (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
  linarith only [hi]

theorem column_average (ν : Measure UnitTorus) [IsProbabilityMeasure ν]
    (hm : Measurable (Function.uncurry F)) (hM : 0 ≤ M) (hu : ∀ z p, ‖F z p‖ ≤ M)
    (Q : UnitTorus × UnitTorus → ℝ) (hi : Integrable Q (ν.prod ν))
    (hf : ∀ p q, ‖pairValue μ F p q‖ ≤ Q (p,q)) :
    (∫ z, ‖∫ p, F z p ∂ν‖^2 ∂μ) ≤ ∫ pq, Q pq ∂ν.prod ν := by
  let R (z : Z) (p : UnitTorus × UnitTorus) := F z p.1 * conj (F z p.2)
  have hR : Measurable (Function.uncurry R) :=
    (hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (continuous_star.measurable.comp
        (hm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hb (z p) : ‖R z p‖ ≤ M*M := by
    unfold R
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (hu _ _) (hu _ _) (norm_nonneg _) hM
  have hh : Integrable (Function.uncurry R) (μ.prod (ν.prod ν)) :=
    (integrable_const (M*M)).mono' hR.aestronglyMeasurable (.of_forall fun _ => hb _ _)
  have he (z) : (∫ p, R z p ∂ν.prod ν) = ((‖∫ p, F z p ∂ν‖^2:ℝ):ℂ) := by
    have hg : Integrable (R z) (ν.prod ν) :=
      (integrable_const _).mono' (hR.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall (hb z))
    rw [integral_prod _ hg]
    unfold R
    simp_rw [integral_const_mul,integral_conj,integral_mul_const,Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h := integral_integral_swap hh
  change (∫ z, ∫ p, R z p ∂ν.prod ν ∂μ) = (∫ pq, ∫ z, R z pq ∂μ ∂ν.prod ν) at h
  simp_rw [he] at h
  rw [integral_complex_ofReal] at h
  have h₀ := norm_integral_le_of_norm_le hi
    (.of_forall (fun p => show ‖∫ z, R z p ∂μ‖ ≤ Q p from hf p.1 p.2))
  rw [← h,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))] at h₀
  exact h₀

theorem scatter {C r : ℝ} (hC : 0 ≤ C) (_hD : 0 ≤ D) (hw : 0 < w) (hr : 0 < r)
    (hα : 0 < α) (hM : 0 ≤ M)
    (h : ColumnMix μ F (M/w^2) (M/w^2) D α w)
    (hm : Measurable (Function.uncurry F))
    (ν : Measure UnitTorus) [IsProbabilityMeasure ν]
    (hmass : (∫ p : UnitTorus × UnitTorus, edge α w p.1 p.2 ∂ν.prod ν) ≤ C*(w/r)^4)
    {g : UnitTorus → ℝ} (hg : Measurable g) (hA : 0 ≤ A) (ha : ∀ p, |g p| ≤ A) :
    (∫ z, ‖∫ p, (↑(g p*w^2):ℂ) * F z p ∂ν‖ ∂μ) ≤
      (1+Real.sqrt (A^2 * M^2 * (3+Real.exp (α*D)) * C)) * (w/r)^2 := by
  let X (z : Z) (p : UnitTorus) := (↑(g p*w^2):ℂ) * F z p
  let S := A^2 * M^2 * (3+Real.exp (α*D))
  have hs : 0 ≤ S := by unfold S; positivity
  have hm' : Measurable (Function.uncurry X) :=
    (Complex.continuous_ofReal.measurable.comp ((hg.comp measurable_snd).mul_const _)).mul hm
  have hx (z p) : ‖X z p‖ ≤ A*M := by
    unfold X
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg w)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (ha _) (sq_nonneg _)) ((h.size p).size z)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  have hm'' : CBound (fun z => ∫ p, X z p ∂ν) (A*M) :=
    ⟨hm'.stronglyMeasurable.integral_prod_right'.measurable,by positivity,fun z =>
      (norm_integral_le_of_norm_le (integrable_const _) (.of_forall (hx z))).trans_eq (by simp)⟩
  let Q := fun p : UnitTorus × UnitTorus => edge α w p.1 p.2
  have hi : Integrable Q (ν.prod ν) :=
    (show Continuous Q by unfold Q edge; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hQ (p q : UnitTorus) : ‖pairValue μ F p q‖ ≤
      (M/w^2)^2*(3+Real.exp (α*D))*edge α w p q := by
    rcases le_or_gt (D*w) (dist p q) with hd|hd
    · refine (h.pair_far p q hd).trans ?_
      unfold edge
      rw [neg_mul]
      exact (le_of_eq (by ring : 3*(M/w^2)*(M/w^2*Real.exp (-(α*(dist p q/w)))) =
        (M/w^2)^2*3*Real.exp (-(α*(dist p q/w))))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)) (by positivity))
    have hh := ((h.size p).product (h.size q).conjugate).average (μ := μ)
    rw [← sq] at hh
    refine hh.trans ?_
    rw [mul_assoc]
    apply le_mul_of_one_le_right (sq_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3))
      (show 0 ≤ edge α w p q by unfold edge; positivity))
    unfold edge
    rw [← Real.exp_add,Real.one_le_exp_iff,neg_mul]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left ((div_le_iff₀ hw).mpr hd.le) hα.le)
  refine rms_abs (by positivity) hm'' ((column_average ν hm' (by positivity) hx _
    (hi.const_mul S) ?_).trans ?_)
  · intro p q
    have he : pairValue μ X p q =
        (↑(g p*w^2):ℂ)*(↑(g q*w^2):ℂ) * pairValue μ F p q := by
      unfold pairValue X
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [map_mul,Complex.conj_ofReal]
      ring
    rw [he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg w)]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (ha p) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (ha q) (sq_nonneg _)) (by positivity) (by positivity))
      (hQ _ _) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold Q S
    field_simp
    ring
  rw [integral_const_mul,mul_pow,← pow_mul]
  exact (mul_le_mul_of_nonneg_left hmass hs).trans ((le_of_eq (mul_assoc _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right ((Real.sq_sqrt (mul_nonneg hs hC)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) 2))
      (by positivity)))

end Critical.Shield.Alarm.OffBall.Source.Mark

