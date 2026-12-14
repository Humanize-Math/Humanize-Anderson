import FixedMass.PhysicalInverseGaussian
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A Gaussian coordinate for two independent white-noise samples, using
the actual Hilbert direct sum of their Cameron–Martin spaces. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal

noncomputable section
namespace FixedMass

variable {X Ω Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {ρ : Measure X} {P : Measure Ω} {Q : Measure Ξ}

abbrev PairedWhiteNoiseTest (ρ : Measure X) := WithLp 2 (Lp ℝ 2 ρ × Lp ℝ 2 ρ)

def pairedWhiteNoiseEvaluate (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q)
    (f : PairedWhiteNoiseTest ρ) (p : Ω × Ξ) : ℝ :=
  W.evaluate f.fst p.1 + V.evaluate f.snd p.2

theorem measurable_pairedWhiteNoiseEvaluate (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q)
    (f : PairedWhiteNoiseTest ρ) : Measurable (pairedWhiteNoiseEvaluate W V f) :=
  ((W.measurable_evaluate _).comp measurable_fst).add ((V.measurable_evaluate _).comp measurable_snd)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem testedCharacteristic_pairedWhiteNoiseEvaluate (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q)
    (f : PairedWhiteNoiseTest ρ) (t : ℝ) :
    testedCharacteristic (P.prod Q) (pairedWhiteNoiseEvaluate W V f) t =
      centeredGaussianChar (‖f‖^2) t := by
  let a (x : Ω) : ℂ := Complex.exp ((↑(t*W.evaluate f.fst x) : ℂ)*Complex.I)
  let b (y : Ξ) : ℂ := Complex.exp ((↑(t*V.evaluate f.snd y) : ℂ)*Complex.I)
  have hA (p : Ω × Ξ) : Complex.exp ((↑(t*pairedWhiteNoiseEvaluate W V f p) : ℂ)*Complex.I) =
      a p.1*b p.2 := by
    simp only [pairedWhiteNoiseEvaluate,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add,a,b]
  change (∫ p, Complex.exp ((↑(t*pairedWhiteNoiseEvaluate W V f p) : ℂ)*Complex.I) ∂P.prod Q) = _
  simp_rw [hA]
  rw [integral_prod_mul]
  change testedCharacteristic P (W.evaluate f.fst) t * testedCharacteristic Q (V.evaluate f.snd) t = _
  rw [W.testedCharacteristic_evaluate,V.testedCharacteristic_evaluate,WithLp.prod_norm_sq_eq_of_L2]
  unfold centeredGaussianChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
private theorem pairedWhiteNoiseEvaluate_ae_add (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q)
    (f g : PairedWhiteNoiseTest ρ) :
    (fun p ↦ pairedWhiteNoiseEvaluate W V f p + pairedWhiteNoiseEvaluate W V g p) =ᵐ[P.prod Q]
      pairedWhiteNoiseEvaluate W V (f+g) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (whiteNoise_ae_evaluate_add W f.fst g.fst),
    Measure.quasiMeasurePreserving_snd.ae (whiteNoise_ae_evaluate_add V f.snd g.snd)] with p hp hq
  change (W.evaluate f.fst p.1 + V.evaluate f.snd p.2) + (W.evaluate g.fst p.1 + V.evaluate g.snd p.2) =
    W.evaluate (f.fst+g.fst) p.1 + V.evaluate (f.snd+g.snd) p.2
  rw [← hp,← hq]
  ring

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
private theorem pairedWhiteNoiseEvaluate_ae_smul (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q)
    (a : ℝ) (f : PairedWhiteNoiseTest ρ) :
    (fun p ↦ a*pairedWhiteNoiseEvaluate W V f p) =ᵐ[P.prod Q] pairedWhiteNoiseEvaluate W V (a • f) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (whiteNoise_ae_evaluate_real_smul W a f.fst),
    Measure.quasiMeasurePreserving_snd.ae (whiteNoise_ae_evaluate_real_smul V a f.snd)] with p hp hq
  change a*(W.evaluate f.fst p.1 + V.evaluate f.snd p.2) =
    W.evaluate (a • f.fst) p.1 + V.evaluate (a • f.snd) p.2
  rw [mul_add,hp,hq]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
private theorem pairedWhiteNoiseEvaluate_ae_finite (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q)
    {I : Type*} [Fintype I] (t : I → ℝ) (f : I → PairedWhiteNoiseTest ρ) :
    (fun p ↦ ∑ i, t i*pairedWhiteNoiseEvaluate W V (f i) p) =ᵐ[P.prod Q]
      pairedWhiteNoiseEvaluate W V (∑ i, t i • f i) := by
  let F : PairedWhiteNoiseTest ρ := ∑ i, t i • f i
  have hf : F.fst = ∑ i, t i • (f i).fst := by
    let pr := (LinearMap.fst ℝ (Lp ℝ 2 ρ) (Lp ℝ 2 ρ)).comp
      (WithLp.linearEquiv 2 ℝ (Lp ℝ 2 ρ × Lp ℝ 2 ρ)).toLinearMap
    change pr (∑ i, t i • f i) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  have hg : F.snd = ∑ i, t i • (f i).snd := by
    let pr := (LinearMap.snd ℝ (Lp ℝ 2 ρ) (Lp ℝ 2 ρ)).comp
      (WithLp.linearEquiv 2 ℝ (Lp ℝ 2 ρ × Lp ℝ 2 ρ)).toLinearMap
    change pr (∑ i, t i • f i) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (W.ae_evaluate_finset_smul Finset.univ t (fun i ↦ (f i).fst)),
    Measure.quasiMeasurePreserving_snd.ae (V.ae_evaluate_finset_smul Finset.univ t (fun i ↦ (f i).snd))] with p hp hq
  change (∑ i, t i*(W.evaluate (f i).fst p.1 + V.evaluate (f i).snd p.2)) =
    W.evaluate F.fst p.1 + V.evaluate F.snd p.2
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,hf,hg,hp,hq]

theorem pairedWhiteNoise_orthogonal_finite_prod (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q)
    {I : Type*} [Fintype I] (f : I → PairedWhiteNoiseTest ρ) (c : PairedWhiteNoiseTest ρ)
    (hc : ∀ i, ⟪f i,c⟫_ℝ = 0) :
    (P.prod Q).map (fun p ↦ ((fun i ↦ pairedWhiteNoiseEvaluate W V (f i) p),pairedWhiteNoiseEvaluate W V c p)) =
      ((P.prod Q).map (fun p i ↦ pairedWhiteNoiseEvaluate W V (f i) p)).prod
        ((P.prod Q).map (pairedWhiteNoiseEvaluate W V c)) :=
  gaussian_orthogonal_finite_prod_of_linearCharacteristic (pairedWhiteNoiseEvaluate W V)
    (measurable_pairedWhiteNoiseEvaluate W V) (fun f ↦ testedCharacteristic_pairedWhiteNoiseEvaluate W V f 1)
    (pairedWhiteNoiseEvaluate_ae_add W V) (pairedWhiteNoiseEvaluate_ae_smul W V)
    f c (fun t ↦ pairedWhiteNoiseEvaluate_ae_finite W V t f) hc

theorem pairedWhiteNoise_orthogonal_array_prod (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q)
    {I : Type} (f : I → PairedWhiteNoiseTest ρ) (c : PairedWhiteNoiseTest ρ)
    (hc : ∀ i, ⟪f i,c⟫_ℝ = 0) :
    (P.prod Q).map (fun p ↦ ((fun i ↦ pairedWhiteNoiseEvaluate W V (f i) p),pairedWhiteNoiseEvaluate W V c p)) =
      ((P.prod Q).map (fun p i ↦ pairedWhiteNoiseEvaluate W V (f i) p)).prod
        ((P.prod Q).map (pairedWhiteNoiseEvaluate W V c)) := by
  let R := P.prod Q
  let A (p : Ω × Ξ) (i : I) := pairedWhiteNoiseEvaluate W V (f i) p
  let C := pairedWhiteNoiseEvaluate W V c
  let μ : Measure (I → ℝ) := R.map A
  let ν : Measure ℝ := R.map C
  let η : Measure ((I → ℝ) × ℝ) := R.map (fun p ↦ (A p,C p))
  have hA : Measurable A := measurable_pi_lambda _ fun i ↦ measurable_pairedWhiteNoiseEvaluate W V (f i)
  have hC : Measurable C := measurable_pairedWhiteNoiseEvaluate W V c
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  change η = μ.prod ν
  symm
  refine Measure.prod_eq_generateFrom
    (C := measurableCylinders (fun _ : I ↦ ℝ)) (D := {s : Set ℝ | MeasurableSet s})
    generateFrom_measurableCylinders MeasurableSpace.generateFrom_measurableSet
    isPiSystem_measurableCylinders MeasurableSpace.isPiSystem_measurableSet
    ⟨fun _ ↦ Set.univ,fun _ ↦ univ_mem_measurableCylinders _,fun _ ↦ measure_lt_top _ _,
      Set.iUnion_const _⟩ ν.toFiniteSpanningSetsIn ?_
  intro S hS T hT
  obtain ⟨j,S',hS',rfl⟩ := (mem_measurableCylinders _).mp hS
  have hr : Measurable (j.restrict : (I → ℝ) → (j → ℝ)) :=
    measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i : I)
  have hrp : Measurable (Prod.map j.restrict (id : ℝ → ℝ)) := hr.prodMap measurable_id
  have hj : (Prod.map j.restrict (id : ℝ → ℝ)) ⁻¹' (S' ×ˢ T) =
      cylinder (α := fun _ : I ↦ ℝ) j S' ×ˢ T := by
    ext p
    rfl
  rw [← hj,← Measure.map_apply hrp (hS'.prod hT)]
  rw [cylinder,← Measure.map_apply hr hS']
  dsimp only [η,μ,ν]
  rw [Measure.map_map hrp (hA.prodMk hC),Measure.map_map hr hA]
  change (R.map (fun p ↦ ((fun i : j ↦ A p i),C p))) (S' ×ˢ T) =
    (R.map (fun p (i : j) ↦ A p i)) S' * (R.map C) T
  rw [pairedWhiteNoise_orthogonal_finite_prod W V (fun i : j ↦ f i) c (fun i ↦ hc i)]
  exact Measure.prod_prod S' T

theorem pairedWhiteNoiseEvaluate_gaussianLaw (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q)
    (c : PairedWhiteNoiseTest ρ) :
    (P.prod Q).map (pairedWhiteNoiseEvaluate W V c) = gaussianReal 0 (‖c‖^2).toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  rw [← testedCharacteristic_eq_charFun (measurable_pairedWhiteNoiseEvaluate W V c),
    testedCharacteristic_pairedWhiteNoiseEvaluate,charFun_gaussianReal,centeredGaussianChar]
  rw [show (((‖c‖^2).toNNReal : ℝ≥0) : ℝ) = ‖c‖^2 from Real.coe_toNNReal _ (sq_nonneg _)]
  congr 1
  push_cast
  ring

def pairedWhiteNoiseDualDirection (c : PairedWhiteNoiseTest ρ) : PairedWhiteNoiseTest ρ :=
  (‖c‖^2)⁻¹ • c

theorem sq_norm_pairedWhiteNoiseDualDirection (c : PairedWhiteNoiseTest ρ) (hc : c ≠ 0) :
    ‖pairedWhiteNoiseDualDirection c‖^2 = (‖c‖^2)⁻¹ := by
  rw [pairedWhiteNoiseDualDirection,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  field_simp
  ring

theorem pairedWhiteNoise_coordinate_remainder_prod (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q)
    {I : Type} [Countable I] (f : I → PairedWhiteNoiseTest ρ) (c : PairedWhiteNoiseTest ρ) (hc : c ≠ 0) :
    let b := pairedWhiteNoiseEvaluate W V (pairedWhiteNoiseDualDirection c)
    let A (p : Ω × Ξ) (i : I) := pairedWhiteNoiseEvaluate W V (f i) p - ⟪c,f i⟫_ℝ*b p
    (P.prod Q).map (fun p ↦ (A p,b p)) =
      ((P.prod Q).map A).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal) := by
  intro b A
  let e := pairedWhiteNoiseDualDirection c
  let F (i : I) := f i - ⟪c,f i⟫_ℝ • e
  have hOrth (i : I) : ⟪F i,e⟫_ℝ = 0 := by
    change ⟪f i - ⟪c,f i⟫_ℝ • e,e⟫_ℝ = _
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      show ‖e‖^2 = (‖c‖^2)⁻¹ from sq_norm_pairedWhiteNoiseDualDirection c hc]
    rw [show e = (‖c‖^2)⁻¹ • c from rfl,real_inner_smul_right,real_inner_comm]
    ring
  have hLaw := pairedWhiteNoise_orthogonal_array_prod W V F e hOrth
  have hR (i : I) :
      (fun p ↦ A p i) =ᵐ[P.prod Q] pairedWhiteNoiseEvaluate W V (F i) := by
    let G := pairedWhiteNoiseEvaluate W V
    let t := ⟪c,f i⟫_ℝ
    filter_upwards [pairedWhiteNoiseEvaluate_ae_add W V (F i) (t • e),
      pairedWhiteNoiseEvaluate_ae_smul W V t e] with p h₁ h₂
    change G (F i) p + G (t • e) p = G (F i+t • e) p at h₁
    change t * G e p = G (t • e) p at h₂
    have hF : F i+t • e = f i := sub_add_cancel _ _
    rw [hF,← h₂] at h₁
    exact (eq_sub_of_add_eq h₁).symm
  have hA : A =ᵐ[P.prod Q] fun p i ↦ pairedWhiteNoiseEvaluate W V (F i) p :=
    (ae_all_iff.mpr hR).mono fun _ h ↦ funext h
  have hAB : (fun p ↦ (A p,b p)) =ᵐ[P.prod Q] fun p ↦
      ((fun i ↦ pairedWhiteNoiseEvaluate W V (F i) p),pairedWhiteNoiseEvaluate W V e p) :=
    hA.mono fun _ h ↦ Prod.ext h rfl
  rw [Measure.map_congr hAB,Measure.map_congr hA,hLaw,pairedWhiteNoiseEvaluate_gaussianLaw,
    show ‖e‖^2 = (‖c‖^2)⁻¹ from sq_norm_pairedWhiteNoiseDualDirection c hc]

end FixedMass
