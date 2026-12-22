import Critical.SpatialRestartModerateRank
noncomputable section
namespace Critical.Stay.Source.Moderate
open PAM4D FixedMass MeasureTheory Modes ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance moderateGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moderateGaussianSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 120000

private def dot (v : Coordinates 4) (k : Grid 4) :=
  ∑ j, periodicFrequency 1 k j * v j

private def along (v : Coordinates 4) (r : ℝ) : UnitTorus :=
  torusProjection4 1 (r • v)

private theorem phase (v : Coordinates 4) (k : Grid 4) (r : ℝ) :
    conj (torusOperatorModeFn 1 k (along v r)) =
      Complex.exp (((-dot v k:ℝ):ℂ) * (r:ℂ) * Complex.I) := by
  simp only [dot,along,torusOperatorModeFn,torusProjection4,inv_one,one_pow,
    Complex.ofReal_one,one_mul,map_prod,← Finset.sum_neg_distrib,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply,← Complex.exp_conj]
  congr 1
  simp only [periodicFrequency,gridPoint,div_one,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_intCast,Complex.ofReal_one,Complex.ofReal_neg,
    map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_intCast]
  ring


def Lipschitz (s : ℝ) (ω : UnitTorus → ℝ) : Prop :=
  ∀ u v, ω u - ω v ≤ dist u v / s

private theorem translated {s : ℝ} (hs : 0 < s) {ω : UnitTorus → ℝ} (hω : Lipschitz s ω)
    (v : Coordinates 4) (hv : ‖v‖ ≤ 2) (r : ℝ) {A : ℝ} (ha : 0 ≤ A) {f : UnitTorusL2}
    (hf : (A,f) ∈ weighted ω) :
    (A * (Real.exp (2/s*r) + Real.exp (-(2/s)*r)), torusTranslationIsometry (along v r) f)
      ∈ weighted ω := by
  let z := along v r
  have hm : MeasurePreserving (fun y : UnitTorus => y-z) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      measurePreserving_add_right (volume : Measure UnitTorus) (-z)
  have h : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖f y‖ ≤ A*Real.exp (ω y) := hf
  filter_upwards [torusTranslationIsometry_coe z f,hm.quasiMeasurePreserving.ae h]
    with y he hy
  change ‖torusTranslationIsometry z f y‖ ≤
    A * (Real.exp (2/s*r) + Real.exp (-(2/s)*r)) * Real.exp (ω y)
  rw [he,mul_assoc]
  refine hy.trans (mul_le_mul_of_nonneg_left ?_ ha)
  have hz : ‖z‖ ≤ ‖r • v‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    exact (QuotientAddGroup.norm_mk_le_norm :
      ‖((r • v) i : AddCircle (1:ℝ))‖ ≤ ‖(r • v) i‖).trans (norm_le_pi_norm _ i)
  have hd : dist (y-z) y ≤ |r| *2 := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    rw [norm_smul,Real.norm_eq_abs] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
  have he' : ω (y-z) ≤ 2/s*|r| + ω y := by
    rw [← sub_le_iff_le_add,show 2/s*|r| = |r| *2/s by ring]
    exact (hω _ _).trans (div_le_div_of_nonneg_right hd hs.le)
  refine (Real.exp_le_exp.mpr he').trans ?_
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rcases le_total 0 r with hr|hr
  · rw [abs_of_nonneg hr]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hr,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem gaussian_phase (t : ℝ) (ht : 0 ≤ t) (v : Coordinates 4) (k : Grid 4) :
    (∫ r, conj (torusOperatorModeFn 1 k (along v r))
      ∂gaussianReal 0 ⟨2*t,by positivity⟩) =
      (freeHeatSymbol t ((dot v k)^2) : ℂ) := by
  simp_rw [phase]
  rw [← charFun_apply_real,charFun_gaussianReal,freeHeatSymbol,Complex.ofReal_exp]
  congr 1
  simp only [NNReal.coe_mk,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring


def gain := 2 * Real.exp 1

theorem gain_pos : 0 < gain := by unfold gain; positivity

variable {s : ℝ} (hs : 0 < s) {ω : UnitTorus → ℝ} (hω : Lipschitz s ω)
include hs hω

private theorem gaussian_step (t : ℝ) (ht : 0 ≤ t) (ht' : t = s^2/4)
    (v : Coordinates 4) (hv : ‖v‖ ≤ 2)
    {A : ℝ} (ha : 0 ≤ A) {f : UnitTorusL2} (hf : (A,f) ∈ weighted ω) :
    ∃ u : UnitTorusL2, (A*gain,u) ∈ weighted ω ∧ ∀ k, (torusOperatorFourierBasis 1).repr u k =
      (torusOperatorFourierBasis 1).repr f k * (freeHeatSymbol t ((dot v k)^2) : ℂ) := by
  let μ := gaussianReal 0 (⟨2*t,by positivity⟩ : ℝ≥0)
  let F (r : ℝ) := torusTranslationIsometry (along v r) f
  have hm : Measurable F := by
    refine measurable_by_fourier F (fun k => ?_)
    simp only [F,repr_shift,phase]
    exact (show Continuous _ by fun_prop).measurable
  let B (r : ℝ) := A * (Real.exp (2/s*r) + Real.exp (-(2/s)*r))
  have hF : ∀ᵐ r ∂μ, (B r,F r) ∈ weighted ω :=
    .of_forall fun r => translated hs hω v hv r ha hf
  have hi : Integrable F μ := by
    refine (integrable_const ‖f‖).mono' hm.aestronglyMeasurable (.of_forall fun r => ?_)
    exact (torusTranslationIsometry (along v r)).norm_map f |>.le
  have he (u : ℝ) : (∫ r, Real.exp (u*r) ∂μ) = Real.exp (2*t*u^2/2) := by
    have hu : μ.map (fun x => x) = μ := Measure.map_id
    simpa only [mgf,zero_mul,zero_add,NNReal.coe_mk] using mgf_gaussianReal hu u
  have hi' (u : ℝ) : Integrable (fun r => Real.exp (u*r)) μ := by
    by_contra hn
    exact (Real.exp_pos _).ne' ((he u).symm.trans (integral_undef hn))
  have hb : Integrable B μ := ((hi' (2/s)).add (hi' (-(2/s)))).const_mul _
  have hb' : (∫ r, B r ∂μ) = A*gain := by
    unfold B gain
    rw [integral_const_mul,integral_add (hi' _) (hi' _),he,he,neg_sq,ht',
      show 2*(s^2/4)*(2/s)^2/2 = 1 by field_simp; ring,two_mul]
  have hw := (weighted_convex ω).integral_mem (weighted_closed ω) hF (hb.prodMk hi)
  rw [integral_pair hb hi,hb'] at hw
  refine ⟨∫ r, F r ∂μ,hw,?_⟩
  intro k
  rw [show (torusOperatorFourierBasis 1).repr (∫ r, F r ∂μ) k =
      ∫ r, (torusOperatorFourierBasis 1).repr (F r) k ∂μ by
        simp only [HilbertBasis.repr_apply_apply,integral_inner hi]]
  simp_rw [F,repr_shift]
  rw [integral_const_mul]
  exact congrArg ((torusOperatorFourierBasis 1).repr f k * ·) (gaussian_phase t ht v k)


private theorem gaussian_steps (t : ℝ) (ht : 0 ≤ t) (ht' : t = s^2/4)
    {I : Type} (v : I → Coordinates 4) (hv : ∀ i, ‖v i‖ ≤ 2)
    {A : ℝ} (ha : 0 ≤ A) {f : UnitTorusL2} (hf : (A,f) ∈ weighted ω) (p : Finset I) :
    ∃ u : UnitTorusL2, (A*gain^p.card,u) ∈ weighted ω ∧ ∀ k, (torusOperatorFourierBasis 1).repr u k =
      (torusOperatorFourierBasis 1).repr f k *
        (freeHeatSymbol t (∑ i ∈ p, (dot (v i) k)^2) : ℂ) := by
  classical
  induction p using Finset.induction_on with
  | empty => exact ⟨f,by simpa using hf,fun k => by simp [freeHeatSymbol]⟩
  | @insert i p hi ih =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨w,hw,hw'⟩ := gaussian_step hs hω t ht ht' (v i) (hv i)
      (mul_nonneg ha (pow_nonneg gain_pos.le _)) hu
    rw [Finset.card_insert_of_not_mem hi,pow_succ,← mul_assoc]
    refine ⟨w,hw,fun k => ?_⟩
    rw [hw',he,Finset.sum_insert hi,mul_assoc,← Complex.ofReal_mul]
    simp only [freeHeatSymbol,← Real.exp_add,mul_add,add_comm]

theorem rank_contraction (t : ℝ) (ht : 0 ≤ t) (ht' : t = s^2/4) {I : Type} [Fintype I]
    (v : I → Coordinates 4) (hv : ∀ i, ‖v i‖ ≤ 2)
    {A : ℝ} (ha : 0 ≤ A) {f g : UnitTorusL2} (hf : (A,f) ∈ weighted ω)
    (hg : ∀ k, (torusOperatorFourierBasis 1).repr g k =
      (freeHeatSymbol t (1 + ∑ i, (∑ j, periodicFrequency 1 k j * v i j)^2) : ℂ) *
        (torusOperatorFourierBasis 1).repr f k) : (A*gain^Fintype.card I,g) ∈ weighted ω := by
  obtain ⟨u,hu,he⟩ := gaussian_steps hs hω t ht ht' v hv ha hf Finset.univ
  have heq : g = (Real.exp (-t):ℂ) • u := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [hg,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,he]
    simp only [freeHeatSymbol,dot,mul_add,mul_one,Real.exp_add,Complex.ofReal_mul]
    ring
  rw [heq]
  filter_upwards [hu,Lp.coeFn_smul (Real.exp (-t):ℂ) u] with y hy h
  rw [h,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans hy

end Critical.Stay.Source.Moderate
