import FixedMass.DistributionDual
import FixedMass.DistributionProductTest

/-!
# Native periodic test topology

The test functions are actual smooth real-valued functions on the Haar
torus. The topology is given by suprema of all iterated derivatives of
their periodic lifts on a compact fundamental cell.
-/

open Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ComplexConjugate ContDiff ENNReal NNReal

noncomputable section

namespace FixedMass

private theorem nat_le_smooth (n : ℕ) : (n : ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

private theorem nat_lt_smooth (n : ℕ) : (n : ℕ∞) < (∞ : WithTop ℕ∞) :=
  WithTop.coe_lt_coe.mpr (by simp)

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

def nativePeriodicTestSubmodule (lift : E → X) : Submodule ℝ C(X, ℂ) where
  carrier := {f | (∀ x, (f x).im = 0) ∧ ContDiff ℝ ∞ (f ∘ lift)}
  zero_mem' := by
    change (∀ _ : X, (0 : ℂ).im = 0) ∧ ContDiff ℝ ∞ (fun _ : E ↦ (0 : ℂ))
    exact ⟨fun _ ↦ Complex.zero_im, contDiff_const⟩
  add_mem' := by
    rintro f g ⟨hf, hfSmooth⟩ ⟨hg, hgSmooth⟩
    change (∀ x, (f x + g x).im = 0) ∧ ContDiff ℝ ∞ (fun x ↦ f (lift x) + g (lift x))
    exact ⟨fun x ↦ by simp only [Complex.add_im, hf x, hg x, add_zero], hfSmooth.add hgSmooth⟩
  smul_mem' := by
    rintro c f ⟨hf, hfSmooth⟩
    change (∀ x, (c • f x).im = 0) ∧ ContDiff ℝ ∞ (fun x ↦ c • f (lift x))
    exact ⟨fun x ↦ by simp only [Complex.smul_im, hf x, smul_zero], hfSmooth.const_smul c⟩

/-- Real native smooth tests, with the cell as a parameter of the topology. -/
def NativePeriodicTest (lift : E → X) (_cell : Compacts E) : Type _ :=
  nativePeriodicTestSubmodule lift

namespace NativePeriodicTest

variable {lift : E → X} {cell : Compacts E}

instance : AddCommGroup (NativePeriodicTest lift cell) :=
  inferInstanceAs (AddCommGroup (nativePeriodicTestSubmodule lift))

instance : Module ℝ (NativePeriodicTest lift cell) :=
  inferInstanceAs (Module ℝ (nativePeriodicTestSubmodule lift))

def value (f : NativePeriodicTest lift cell) : C(X, ℂ) := (f : nativePeriodicTestSubmodule lift).1

def mk (f : C(X, ℂ)) (hReal : ∀ x, (f x).im = 0) (hSmooth : ContDiff ℝ ∞ (f ∘ lift)) :
    NativePeriodicTest lift cell :=
  (⟨f, hReal, hSmooth⟩ : nativePeriodicTestSubmodule lift)

theorem im_zero (f : NativePeriodicTest lift cell) (x : X) : (f.value x).im = 0 :=
  (f : nativePeriodicTestSubmodule lift).2.1 x

theorem smooth (f : NativePeriodicTest lift cell) : ContDiff ℝ ∞ (f.value ∘ lift) :=
  (f : nativePeriodicTestSubmodule lift).2.2

@[ext]
theorem ext {f g : NativePeriodicTest lift cell} (h : ∀ x, f.value x = g.value x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

@[simp] theorem value_mk (f : C(X, ℂ)) hReal hSmooth :
    (mk (lift := lift) (cell := cell) f hReal hSmooth).value = f := rfl

@[simp] theorem value_add (f g : NativePeriodicTest lift cell) :
    (f + g).value = f.value + g.value := rfl

@[simp] theorem value_smul (c : ℝ) (f : NativePeriodicTest lift cell) :
    (c • f).value = c • f.value := rfl

def derivativeRestriction (n : ℕ) :
    NativePeriodicTest lift cell →ₗ[ℝ] C(cell, E[×n]→L[ℝ] ℂ) where
  toFun f := ⟨fun x ↦ iteratedFDeriv ℝ n (f.value ∘ lift) x.1,
    (f.smooth.continuous_iteratedFDeriv (nat_le_smooth n)).comp continuous_subtype_val⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    exact iteratedFDeriv_add_apply' ((f.smooth.of_le (nat_le_smooth n)).contDiffAt)
      ((g.smooth.of_le (nat_le_smooth n)).contDiffAt)
  map_smul' c f := by
    apply ContinuousMap.ext
    intro x
    exact iteratedFDeriv_const_smul_apply' (a := c)
      ((f.smooth.of_le (nat_le_smooth n)).contDiffAt)

/-- The supremum norm of the order-`n` derivative on the fundamental cell. -/
def derivativeSeminorm (n : ℕ) : Seminorm ℝ (NativePeriodicTest lift cell) :=
  (normSeminorm ℝ C(cell, E[×n]→L[ℝ] ℂ)).comp (derivativeRestriction n)

instance : TopologicalSpace (NativePeriodicTest lift cell) :=
  (SeminormFamily.moduleFilterBasis (derivativeSeminorm (lift := lift) (cell := cell))).topology

theorem withSeminorms : WithSeminorms (derivativeSeminorm (lift := lift) (cell := cell)) := ⟨rfl⟩

instance : IsTopologicalAddGroup (NativePeriodicTest lift cell) :=
  (withSeminorms (lift := lift) (cell := cell)).topologicalAddGroup

instance : ContinuousSMul ℝ (NativePeriodicTest lift cell) :=
  (withSeminorms (lift := lift) (cell := cell)).continuousSMul

theorem norm_derivative_le (n : ℕ) (f : NativePeriodicTest lift cell) {x : E} (hx : x ∈ cell) :
    ‖iteratedFDeriv ℝ n (f.value ∘ lift) x‖ ≤ derivativeSeminorm n f :=
  ContinuousMap.norm_coe_le_norm (derivativeRestriction n f) ⟨x, hx⟩

theorem derivativeSeminorm_le (n : ℕ) (f : NativePeriodicTest lift cell) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x ∈ cell, ‖iteratedFDeriv ℝ n (f.value ∘ lift) x‖ ≤ R) :
    derivativeSeminorm n f ≤ R :=
  (ContinuousMap.norm_le (derivativeRestriction n f) hR).2 fun x ↦ h x.1 x.2

end NativePeriodicTest

def torusNativeCell : Compacts (Coordinates 4) :=
  ⟨Icc (0 : Coordinates 4) (fun _ ↦ 1), isCompact_Icc⟩

def torusNativeProductCell : Compacts (Coordinates 4 × Coordinates 4) :=
  ⟨(torusNativeCell : Set (Coordinates 4)) ×ˢ torusNativeCell,
   torusNativeCell.isCompact.prod torusNativeCell.isCompact⟩

abbrev UnitTorusNativeTestSpace := NativePeriodicTest (torusProjection4 1) torusNativeCell

abbrev UnitTorusNativeKernelTestSpace :=
  NativePeriodicTest (fun x : Coordinates 4 × Coordinates 4 ↦
    (torusProjection4 1 x.1, torusProjection4 1 x.2)) torusNativeProductCell

private def multilinearEvaluation (n : ℕ) (d : E) : (E[×n]→L[ℝ] ℂ) →L[ℝ] ℂ :=
  ({ toFun := fun g ↦ g (fun _ ↦ d)
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : (E[×n]→L[ℝ] ℂ) →ₗ[ℝ] ℂ).mkContinuous
    (∏ _ : Fin n, ‖d‖) fun g ↦ by
      rw [mul_comm]
      exact g.le_opNorm _

private theorem smoothDirectionalJet_eq_iterated (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (d : E) (n : ℕ) :
    smoothDirectionalJet d f n = fun x ↦ iteratedFDeriv ℝ n f x (fun _ ↦ d) := by
  induction n with
  | zero =>
    funext x
    exact (iteratedFDeriv_zero_apply (fun _ : Fin 0 ↦ d)).symm
  | succ n ih =>
    funext x
    rw [smoothDirectionalJet, ih, iteratedFDeriv_succ_apply_left]
    let L := multilinearEvaluation n d
    change fderiv ℝ (L ∘ iteratedFDeriv ℝ n f) x d =
      L (fderiv ℝ (iteratedFDeriv ℝ n f) x d)
    have h := (L.hasFDerivAt (x := iteratedFDeriv ℝ n f x)).comp x
      ((hf.differentiable_iteratedFDeriv (nat_lt_smooth n) x).hasFDerivAt)
    exact congrArg (· d) h.fderiv

private theorem nativeSmoothDirectionalJet_norm_le {lift : E → X} {cell : Compacts E}
    (f : NativePeriodicTest lift cell) (d : E) (hd : ‖d‖ ≤ 1) (n : ℕ) {x : E} (hx : x ∈ cell) :
    ‖smoothDirectionalJet d (f.value ∘ lift) n x‖ ≤ NativePeriodicTest.derivativeSeminorm n f := by
  rw [smoothDirectionalJet_eq_iterated _ f.smooth]
  refine (ContinuousMultilinearMap.unit_le_opNorm _ ?_).trans (f.norm_derivative_le n hx)
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ hd

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unitNativeOperatorMode_norm (k : Grid 4) (x : UnitTorus) :
    ‖torusOperatorModeFn 1 k x‖ = 1 := by
  simp [torusOperatorModeFn, norm_prod, Circle.norm_coe]

private theorem unitNativePureDerivative_coefficient_bound (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (j : Fin 4) (n : ℕ) (k : Grid 4) (B : ℝ)
    (hB : ∀ x ∈ torusNativeCell,
      ‖smoothDirectionalJet (Pi.single j (1 : ℝ)) (fun y ↦ F (torusProjection4 1 y)) n x‖ ≤ B) :
    |periodicFrequency 1 k j| ^ n * ‖unitNativeFourierCoefficient F k‖ ≤
      B * (periodMeasure4 1).real univ := by
  let μ := periodMeasure4 1
  letI : IsFiniteMeasure μ := periodMeasure4_finite zero_lt_one
  let J := smoothDirectionalJet (Pi.single j (1 : ℝ)) (fun y ↦ F (torusProjection4 1 y)) n
  obtain ⟨_, hCell⟩ := torusSmooth_compactCell (L := 1) zero_lt_one
  have hNorm : ∀ᵐ x ∂μ, ‖conj (torusOperatorModeFn 1 k (torusProjection4 1 x)) * J x‖ ≤ B :=
    hCell.mono fun x hx ↦ by
      rw [norm_mul, Complex.norm_conj, unitNativeOperatorMode_norm, one_mul]
      exact hB x hx
  have h := norm_integral_le_of_norm_le_const hNorm
  rw [show (∫ x, conj (torusOperatorModeFn 1 k (torusProjection4 1 x)) * J x ∂μ) =
    (Complex.I * (periodicFrequency 1 k j : ℂ)) ^ n * unitNativeFourierCoefficient F k
      from torusSmoothDirectionalJet_spatialCoefficient F hF k j n] at h
  simpa only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_eq_abs]
    using h

private theorem unitNativeDirectionalCoefficient_bound (F : UnitTorusNativeTestSpace)
    (j : Fin 4) (n : ℕ) (k : Grid 4) :
    |periodicFrequency 1 k j| ^ n * ‖unitNativeFourierCoefficient F.value k‖ ≤
      NativePeriodicTest.derivativeSeminorm n F * (periodMeasure4 1).real univ :=
  unitNativePureDerivative_coefficient_bound F.value F.smooth j n k _
    (fun _ hx ↦ nativeSmoothDirectionalJet_norm_le F (Pi.single j (1 : ℝ))
      (by rw [Pi.norm_single, norm_one]) n hx)

private theorem unitTorusModeWeight_max_le (k : Grid 4) (r : ℝ) (hr : 1 ≤ r)
    (h : ∀ j, |periodicFrequency 1 k j| ≤ r) (b : Bool) :
    unitTorusModeWeight (k, b) ≤ 5 * r ^ 2 := by
  have h₁ : 1 ≤ r ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hr 2
  have h₂ : (∑ j : Fin 4, periodicFrequency 1 k j ^ 2) ≤ 4 * r ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin 4, r ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs (periodicFrequency 1 k j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
      _ = _ := by simp
  change 1 + ∑ j : Fin 4, periodicFrequency 1 k j ^ 2 ≤ 5 * r ^ 2
  linarith

private theorem unitNativeRealFourierCoefficient_norm_bound (F : UnitTorusNativeTestSpace)
    (n : ℕ) (i : RealTorusMode) :
    unitTorusModeWeight i ^ n * |unitNativeRealFourierCoefficient F.value i| ≤
      (5 ^ n * (periodMeasure4 1).real univ) *
        ({0, 2 * n} : Finset ℕ).sup NativePeriodicTest.derivativeSeminorm F := by
  obtain ⟨k, b⟩ := i
  let s := ({0, 2 * n} : Finset ℕ).sup NativePeriodicTest.derivativeSeminorm F
  let g (j : Fin 4) := |periodicFrequency 1 k j|
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    g Finset.univ_nonempty
  let r := max 1 (g j)
  have hr : 1 ≤ r := le_max_left _ _
  have hWeight := unitTorusModeWeight_max_le k r hr
    (fun i ↦ (hj i (Finset.mem_univ _)).trans (le_max_right _ _)) b
  have hLe (i : ℕ) (hi : i ∈ ({0, 2 * n} : Finset ℕ)) :
      NativePeriodicTest.derivativeSeminorm i F ≤ s :=
    (Finset.le_sup (f := NativePeriodicTest.derivativeSeminorm) hi) F
  have hCoeff : r ^ (2 * n) * ‖unitNativeFourierCoefficient F.value k‖ ≤
      s * (periodMeasure4 1).real univ := by
    have hMass : 0 ≤ (periodMeasure4 1).real univ := ENNReal.toReal_nonneg
    rcases le_total (g j) 1 with h | h
    · rw [show r = 1 by exact max_eq_left h, one_pow, one_mul]
      have hZero := unitNativeDirectionalCoefficient_bound F j 0 k
      rw [pow_zero, one_mul] at hZero
      exact hZero.trans (mul_le_mul_of_nonneg_right (hLe 0 (by simp)) hMass)
    · rw [show r = g j by exact max_eq_right h]
      exact (unitNativeDirectionalCoefficient_bound F j (2 * n) k).trans
        (mul_le_mul_of_nonneg_right (hLe (2 * n) (by simp)) hMass)
  have hReal : |unitNativeRealFourierCoefficient F.value (k, b)| ≤
      ‖unitNativeFourierCoefficient F.value k‖ := by
    cases b
    · exact Complex.abs_re_le_norm _
    · simpa only [unitNativeRealFourierCoefficient, if_true, abs_neg] using
        Complex.abs_im_le_norm (unitNativeFourierCoefficient F.value k)
  calc
    _ ≤ unitTorusModeWeight (k, b) ^ n * ‖unitNativeFourierCoefficient F.value k‖ :=
      mul_le_mul_of_nonneg_left hReal
        (pow_nonneg (zero_le_one.trans (one_le_unitTorusModeWeight _)) _)
    _ ≤ (5 * r ^ 2) ^ n * ‖unitNativeFourierCoefficient F.value k‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans (one_le_unitTorusModeWeight _)) hWeight _) (norm_nonneg _)
    _ = 5 ^ n * (r ^ (2 * n) * ‖unitNativeFourierCoefficient F.value k‖) := by
      rw [mul_pow, pow_mul r 2 n, mul_assoc]
    _ ≤ 5 ^ n * (s * (periodMeasure4 1).real univ) :=
      mul_le_mul_of_nonneg_left hCoeff (by positivity)
    _ = _ := by change _ = (5 ^ n * (periodMeasure4 1).real univ) * s; ring

namespace FourierDistribution

variable {I V : Type*}

private def weightedL1 (w : I → ℝ) (hw : ∀ i, 1 ≤ w i) (a : RapidTest w) (n : ℕ) :
    CoefficientL1 I :=
  ⟨fun i ↦ w i ^ n * a.1 i, memℓp_gen ((a.2 n).congr fun i ↦ by
    rw [ENNReal.toReal_one, Real.rpow_one, norm_mul, Real.norm_of_nonneg
      (pow_nonneg (zero_le_one.trans (hw i)) _), Real.norm_eq_abs])⟩

def rapidCoefficientOfTest (w : I → ℝ) (hw : ∀ i, 1 ≤ w i) (a : RapidTest w) :
    RapidCoefficientSpace w :=
  ⟨weightedL1 w hw a, fun n i ↦ by
    change w i ^ n * a.1 i = w i ^ n * (w i ^ (0 : ℕ) * a.1 i)
    rw [pow_zero, one_mul]⟩

@[simp]
theorem rapidCoefficientOfTest_apply (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (a : RapidTest w) (n : ℕ) (i : I) : (rapidCoefficientOfTest w hw a).1 n i = w i ^ n * a.1 i :=
  rfl

theorem rapidCoefficientOfTest_seminorm (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (a : RapidTest w) (n : ℕ) :
    rapidCoefficientSeminorm w n (rapidCoefficientOfTest w hw a) =
      ∑' i, w i ^ n * |a.1 i| := by
  rw [← (rapidCoefficient_norm_hasSum (rapidCoefficientOfTest w hw a) n).tsum_eq]
  congr with i
  rw [rapidCoefficientOfTest_apply, norm_mul, Real.norm_of_nonneg
    (pow_nonneg (zero_le_one.trans (hw i)) _), Real.norm_eq_abs]

private def analysisLinear [AddCommGroup V] [Module ℝ V]
    (w : I → ℝ) (hw : ∀ i, 1 ≤ w i) (A : V →ₗ[ℝ] (I → ℝ))
    (hA : ∀ u n, Summable (fun i ↦ w i ^ n * |A u i|)) :
    V →ₗ[ℝ] RapidCoefficientSpace w where
  toFun u := rapidCoefficientOfTest w hw ⟨A u, hA u⟩
  map_add' u v := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    funext i
    change w i ^ n * A (u + v) i = w i ^ n * A u i + w i ^ n * A v i
    simp only [map_add, Pi.add_apply, mul_add]
  map_smul' c u := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    funext i
    change w i ^ n * A (c • u) i = c * (w i ^ n * A u i)
    rw [map_smul]
    change w i ^ n * (c * A u i) = _
    ring

private theorem analysisBound_of_weightedSup [AddCommGroup V] [Module ℝ V]
    (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (hSum : Summable (fun i ↦ (w i ^ 4)⁻¹))
    (A : V →ₗ[ℝ] (I → ℝ)) (hA : ∀ u n, Summable (fun i ↦ w i ^ n * |A u i|))
    (q : ℕ → Seminorm ℝ V)
    (h : ∀ n, ∃ (s : Finset ℕ) (C : ℝ≥0),
      ∀ u i, w i ^ n * |A u i| ≤ C * s.sup q u) :
    Seminorm.IsBounded q (rapidCoefficientSeminorm w) (analysisLinear w hw A hA) := by
  intro n
  obtain ⟨s, C, hC⟩ := h (n + 4)
  let Z := ∑' i, (w i ^ 4)⁻¹
  have hZ : 0 ≤ Z := tsum_nonneg fun i ↦ inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (hw i)) _)
  refine ⟨s, C * ⟨Z, hZ⟩, fun u ↦ ?_⟩
  change rapidCoefficientSeminorm w n (rapidCoefficientOfTest w hw ⟨A u, hA u⟩) ≤
    ((C : ℝ) * Z) * s.sup q u
  rw [rapidCoefficientOfTest_seminorm]
  have hWeight (i : I) : 0 < w i := zero_lt_one.trans_le (hw i)
  have hBound (i : I) : w i ^ n * |A u i| ≤ ((C : ℝ) * s.sup q u) * (w i ^ 4)⁻¹ := by
    apply (le_mul_inv_iff₀ (pow_pos (hWeight i) _)).mpr
    convert hC u i using 1
    rw [pow_add]
    ring
  calc
    _ ≤ ∑' i, ((C : ℝ) * s.sup q u) * (w i ^ 4)⁻¹ :=
      (hA u n).tsum_le_tsum hBound (hSum.mul_left _)
    _ = _ := by rw [hSum.tsum_mul_left]; ring

end FourierDistribution

private theorem summable_torusInverseWeight :
    Summable (fun i ↦ (unitTorusModeWeight i ^ 4)⁻¹) :=
  (ENNReal.summable_toReal unitTorusModeWeight_inverse_sum.ne).congr fun i ↦ by
    rw [ENNReal.toReal_ofReal (sq_nonneg _), inv_pow, ← pow_mul]

private theorem unitNativeFourierCoefficient_add (F H : C(UnitTorus, ℂ)) (k : Grid 4) :
    unitNativeFourierCoefficient (F + H) k =
      unitNativeFourierCoefficient F k + unitNativeFourierCoefficient H k := by
  have h (G : C(UnitTorus, ℂ)) :
      Integrable (fun x ↦ conj (torusOperatorModeFn 1 k x) * G x) :=
    Continuous.integrable_of_hasCompactSupport
      ((Complex.continuous_conj.comp (torusSmoothMode_continuous k)).mul G.continuous)
      (HasCompactSupport.of_compactSpace _)
  unfold unitNativeFourierCoefficient
  simp_rw [ContinuousMap.add_apply, mul_add]
  exact integral_add (h F) (h H)

private theorem unitNativeFourierCoefficient_smul (c : ℝ) (F : C(UnitTorus, ℂ)) (k : Grid 4) :
    unitNativeFourierCoefficient (c • F) k = c • unitNativeFourierCoefficient F k := by
  unfold unitNativeFourierCoefficient
  simp_rw [ContinuousMap.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  calc
    _ = ∫ x : UnitTorus, (c : ℂ) * (conj (torusOperatorModeFn 1 k x) * F x) := by
      apply integral_congr_ae
      filter_upwards with x
      exact mul_left_comm (conj (torusOperatorModeFn 1 k x)) (c : ℂ) (F x)
    _ = _ := integral_const_mul _ _

private def unitNativeCoordinateLinear : UnitTorusNativeTestSpace →ₗ[ℝ] (RealTorusMode → ℝ) where
  toFun F := unitNativeRealFourierCoefficient F.value
  map_add' F H := by
    funext i
    rcases i with ⟨k, b⟩
    cases b <;> simp [unitNativeRealFourierCoefficient, unitNativeFourierCoefficient_add, neg_add, add_comm]
  map_smul' c F := by
    funext i
    rcases i with ⟨k, b⟩
    cases b <;> simp [unitNativeRealFourierCoefficient, unitNativeFourierCoefficient_smul,
      Complex.smul_re, Complex.smul_im, mul_neg]

def unitNativeFourierAnalysis :
    UnitTorusNativeTestSpace →L[ℝ] RapidCoefficientSpace unitTorusModeWeight := by
  let A := unitNativeCoordinateLinear
  have hA (F : UnitTorusNativeTestSpace) (n : ℕ) :
      Summable (fun i ↦ unitTorusModeWeight i ^ n * |A F i|) :=
    unitNativeRealFourierCoefficient_summable F.value F.smooth n
  let L := FourierDistribution.analysisLinear unitTorusModeWeight one_le_unitTorusModeWeight A hA
  refine ⟨L, Seminorm.continuous_from_bounded NativePeriodicTest.withSeminorms
    (rapidCoefficient_withSeminorms unitTorusModeWeight) L ?_⟩
  refine FourierDistribution.analysisBound_of_weightedSup _ _ summable_torusInverseWeight _ _
    _ fun n ↦ ?_
  refine ⟨{0, 2 * n}, ⟨5 ^ n * (periodMeasure4 1).real univ, by positivity⟩, ?_⟩
  exact fun F i ↦ unitNativeRealFourierCoefficient_norm_bound F n i

@[simp]
theorem unitNativeFourierAnalysis_coeff (F : UnitTorusNativeTestSpace) (i : RealTorusMode) :
    (unitNativeFourierAnalysis F).1 0 i = unitNativeRealFourierCoefficient F.value i := by
  change unitTorusModeWeight i ^ (0 : ℕ) * _ = _
  rw [pow_zero, one_mul]
  rfl

def unitTorusNativeStrongDistribution (d : UnitTorusDistribution) :
    UnitTorusNativeTestSpace →L[ℝ] ℝ :=
  (FourierDistribution.toStrongDual one_le_unitTorusModeWeight d).comp unitNativeFourierAnalysis

theorem continuous_unitTorusNativeStrongDistribution : Continuous unitTorusNativeStrongDistribution :=
  (ContinuousLinearMap.precomp ℝ unitNativeFourierAnalysis).continuous.comp
    (FourierDistribution.continuous_toStrongDual one_le_unitTorusModeWeight summable_torusInverseWeight)

@[simp]
theorem unitTorusNativeStrongDistribution_apply (d : UnitTorusDistribution) (F : UnitTorusNativeTestSpace) :
    unitTorusNativeStrongDistribution d F = d.pair (unitNativeTest F.value F.smooth) := by
  change (∑' i, d.coeff i * (unitNativeFourierAnalysis F).1 0 i) = _
  simp only [unitNativeFourierAnalysis_coeff, FourierDistribution.pair]
  rfl

namespace FourierDistribution

variable {I : Type*}

def rapidTestOfCoefficient (w : I → ℝ) (hw : ∀ i, 1 ≤ w i) (u : RapidCoefficientSpace w) :
    RapidTest w :=
  ⟨u.1 0, fun n ↦ (rapidCoefficient_norm_hasSum u n).summable.congr fun i ↦ by
    rw [u.property n i, norm_mul, Real.norm_of_nonneg
      (pow_nonneg (zero_le_one.trans (hw i)) _), Real.norm_eq_abs]⟩

end FourierDistribution

private abbrev TorusRapid := RapidCoefficientSpace unitTorusModeWeight

private def torusSynthesisValue (u : TorusRapid) : C(UnitTorus, ℂ) :=
  let F := unitNativeFourierSynthesis
    (FourierDistribution.rapidTestOfCoefficient unitTorusModeWeight one_le_unitTorusModeWeight u)
  ⟨fun x ↦ (F x : ℂ), Complex.continuous_ofReal.comp F.continuous⟩

private theorem summable_unitTorusSynthesisTerm (u : TorusRapid) (x : UnitTorus) :
    Summable (fun i ↦ u.1 0 i * realTorusModeFn i x) := by
  have h : Summable (fun i ↦ |u.1 0 i|) := by
    simpa only [Real.norm_eq_abs] using (rapidCoefficient_norm_hasSum u 0).summable
  refine Summable.of_norm_bounded _ h fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_realTorusModeFn i x)

private def unitTorusSynthesisLinear : TorusRapid →ₗ[ℝ] UnitTorusNativeTestSpace where
  toFun u := NativePeriodicTest.mk (torusSynthesisValue u)
    (fun _ ↦ Complex.ofReal_im _)
    (Complex.ofRealCLM.contDiff.comp (contDiff_unitNativeFourierSynthesis _))
  map_add' u v := by
    apply NativePeriodicTest.ext
    intro x
    change ((∑' i, (u.1 0 i + v.1 0 i) * realTorusModeFn i x : ℝ) : ℂ) =
      ((∑' i, u.1 0 i * realTorusModeFn i x : ℝ) : ℂ) +
      ((∑' i, v.1 0 i * realTorusModeFn i x : ℝ) : ℂ)
    simp only [add_mul, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal ((summable_unitTorusSynthesisTerm u x).tsum_add
      (summable_unitTorusSynthesisTerm v x))
  map_smul' c u := by
    apply NativePeriodicTest.ext
    intro x
    change ((∑' i, c * u.1 0 i * realTorusModeFn i x : ℝ) : ℂ) =
      c • ((∑' i, u.1 0 i * realTorusModeFn i x : ℝ) : ℂ)
    simp only [mul_assoc, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, ← Complex.ofReal_mul]
    simpa only [Complex.ofReal_mul] using
      congrArg Complex.ofReal ((summable_unitTorusSynthesisTerm u x).tsum_mul_left c)

private theorem unitTorusSynthesisDerivativeBound (n : ℕ) (u : TorusRapid) :
    NativePeriodicTest.derivativeSeminorm n (unitTorusSynthesisLinear u) ≤
      4 ^ n * rapidCoefficientSeminorm unitTorusModeWeight n u := by
  let t (i : RealTorusMode) (x : Coordinates 4) :=
    u.1 0 i • realTorusModeFn i (torusProjection4 1 x)
  let B (m : ℕ) (i : RealTorusMode) :=
    (4 : ℝ) ^ m * (unitTorusModeWeight i ^ m * |u.1 0 i|)
  have hp (m : ℕ) : HasSum (B m) (4 ^ m * rapidCoefficientSeminorm unitTorusModeWeight m u) :=
    ((rapidCoefficient_norm_hasSum u m).mul_left ((4 : ℝ) ^ m)).congr_fun fun i ↦ by
      rw [u.property m i, norm_mul, Real.norm_of_nonneg
        (pow_nonneg (zero_le_one.trans (one_le_unitTorusModeWeight i)) _), Real.norm_eq_abs]
  have ht (i : RealTorusMode) : ContDiff ℝ ∞ (t i) :=
    (contDiff_realTorusModeFn_lift i).const_smul _
  have hTerm (m : ℕ) (i : RealTorusMode) (x : Coordinates 4) :
      ‖iteratedFDeriv ℝ m (t i) x‖ ≤ B m i := by
    rw [show iteratedFDeriv ℝ m (t i) x = u.1 0 i • iteratedFDeriv ℝ m
      (fun z : Coordinates 4 ↦ realTorusModeFn i (torusProjection4 1 z)) x from
      iteratedFDeriv_const_smul_apply' (a := u.1 0 i)
        ((contDiff_realTorusModeFn_lift i).of_le (nat_le_smooth m)).contDiffAt]
    refine (norm_smul_le (u.1 0 i) (iteratedFDeriv ℝ m
      (fun z : Coordinates 4 ↦ realTorusModeFn i (torusProjection4 1 z)) x)).trans ?_
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |u.1 0 i| * (4 * unitTorusModeWeight i) ^ m :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_realTorusModeFn_lift m i x) (abs_nonneg _)
      _ = _ := by simp only [B, mul_pow]; ring
  let S (x : Coordinates 4) := ∑' i, t i x
  have hS : ContDiff ℝ ∞ S := contDiff_tsum ht (fun m _ ↦ (hp m).summable)
    (fun m i x _ ↦ hTerm m i x)
  have hReal (x : Coordinates 4) : ‖iteratedFDeriv ℝ n S x‖ ≤
      4 ^ n * rapidCoefficientSeminorm unitTorusModeWeight n u := by
    rw [show iteratedFDeriv ℝ n S x = ∑' i, iteratedFDeriv ℝ n (t i) x from
      iteratedFDeriv_tsum_apply ht (fun m _ ↦ (hp m).summable) (fun m i y _ ↦ hTerm m i y)
        le_top x]
    have hs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (iteratedFDeriv ℝ n (t i) x))
      (fun i ↦ hTerm n i x) (hp n).summable
    exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun i ↦ hTerm n i x)
      (hp n).summable).trans_eq (hp n).tsum_eq)
  have hCLM : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  refine NativePeriodicTest.derivativeSeminorm_le n _ (by positivity) fun x _ ↦ ?_
  change ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ S) x‖ ≤ _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left ((hS.of_le (nat_le_smooth n)).contDiffAt) le_rfl]
  exact (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hCLM).trans (hReal x))

def unitNativeFourierSynthesisCLM : TorusRapid →L[ℝ] UnitTorusNativeTestSpace := by
  refine ⟨unitTorusSynthesisLinear, Seminorm.continuous_from_bounded
    (rapidCoefficient_withSeminorms unitTorusModeWeight) NativePeriodicTest.withSeminorms
      unitTorusSynthesisLinear ?_⟩
  intro n
  refine ⟨{n}, 4 ^ n, ?_⟩
  rw [Finset.sup_singleton]
  exact unitTorusSynthesisDerivativeBound n

theorem unitNativeFourierSynthesisCLM_analysis (F : UnitTorusNativeTestSpace) :
    unitNativeFourierSynthesisCLM (unitNativeFourierAnalysis F) = F := by
  apply NativePeriodicTest.ext
  intro x
  have ht : FourierDistribution.rapidTestOfCoefficient _ one_le_unitTorusModeWeight
      (unitNativeFourierAnalysis F) = unitNativeTest F.value F.smooth := by
    apply Subtype.ext
    funext i
    exact unitNativeFourierAnalysis_coeff F i
  change ((unitNativeFourierSynthesis (FourierDistribution.rapidTestOfCoefficient _
    one_le_unitTorusModeWeight (unitNativeFourierAnalysis F)) x : ℝ) : ℂ) = F.value x
  rw [ht]
  exact unitNativeFourierSynthesis_fourier F.value F.smooth F.im_zero x

abbrev UnitTorusCanonicalCoefficientSpace := LinearMap.range unitNativeFourierAnalysis.toLinearMap

/-- The native derivative topology and the rapid topology agree on the
canonical coefficient range of the redundant real mode coordinates. -/
def unitNativeFourierAnalysisEquiv :
    UnitTorusNativeTestSpace ≃L[ℝ] UnitTorusCanonicalCoefficientSpace where
  toLinearEquiv :=
    { toFun := fun F ↦ ⟨unitNativeFourierAnalysis F, ⟨F, rfl⟩⟩
      invFun := fun a ↦ unitNativeFourierSynthesisCLM a.1
      left_inv := unitNativeFourierSynthesisCLM_analysis
      right_inv := by
        rintro ⟨_, F, rfl⟩
        apply Subtype.ext
        exact congrArg unitNativeFourierAnalysis (unitNativeFourierSynthesisCLM_analysis F)
      map_add' := fun F H ↦ Subtype.ext (map_add unitNativeFourierAnalysis F H)
      map_smul' := fun c F ↦ Subtype.ext (map_smul unitNativeFourierAnalysis c F) }
  continuous_toFun := unitNativeFourierAnalysis.continuous.subtype_mk _
  continuous_invFun := unitNativeFourierSynthesisCLM.continuous.comp continuous_subtype_val

private theorem directionalJet_comp_affine {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : U →L[ℝ] V) (b : V) (f : V → ℂ) (hf : ContDiff ℝ ∞ f) (d : U) (n : ℕ) :
    smoothDirectionalJet d (fun x ↦ f (A x + b)) n =
      fun x ↦ smoothDirectionalJet (A d) f n (A x + b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [smoothDirectionalJet, smoothDirectionalJet, ih]
    have hF := ((smoothDirectionalJet_contDiff (A d) hf n).differentiable (by simp)
      (A x + b)).hasFDerivAt
    have hA := (A.hasFDerivAt (x := x)).add_const b
    exact congrArg (fun D : U →L[ℝ] ℂ ↦ D d) (hF.comp x hA).fderiv

private abbrev KernelTorus := UnitTorus × UnitTorus

private def kernelLeftSlice (F : UnitTorusNativeKernelTestSpace) (y : UnitTorus) : C(UnitTorus, ℂ) :=
  ⟨fun x ↦ F.value (x, y), F.value.continuous.comp (continuous_id.prodMk continuous_const)⟩

private theorem kernelLeftSlice_contDiff (F : UnitTorusNativeKernelTestSpace) (y : UnitTorus) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ kernelLeftSlice F y (torusProjection4 1 x)) := by
  simpa only [kernelLeftSlice, ContinuousMap.coe_mk, Function.comp_def, torusProjection4_representative]
    using F.smooth.comp (contDiff_id.prodMk (contDiff_const (c := torusRepresentative4 1 y)))

private theorem nativeRepresentative_mem (y : UnitTorus) : torusRepresentative4 1 y ∈ torusNativeCell :=
  ⟨fun j ↦ ((AddCircle.measurableEquivIco 1 0 (y j)).property).1,
   fun j ↦ by simpa only [zero_add] using
     (((AddCircle.measurableEquivIco 1 0 (y j)).property).2).le⟩

private theorem kernelLeftSlice_coeffBound (F : UnitTorusNativeKernelTestSpace) (y : UnitTorus)
    (j : Fin 4) (n : ℕ) (k : Grid 4) :
    |periodicFrequency 1 k j| ^ n * ‖unitNativeFourierCoefficient (kernelLeftSlice F y) k‖ ≤
      NativePeriodicTest.derivativeSeminorm n F * (periodMeasure4 1).real univ := by
  refine unitNativePureDerivative_coefficient_bound _ (kernelLeftSlice_contDiff F y) j n k _
    fun x hx ↦ ?_
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let P (z : Coordinates 4 × Coordinates 4) :=
    (torusProjection4 1 z.1, torusProjection4 1 z.2)
  let z := torusRepresentative4 1 y
  have hAff := congrFun (directionalJet_comp_affine
    (ContinuousLinearMap.inl ℝ (Coordinates 4) (Coordinates 4)) ((0 : Coordinates 4), z)
    (F.value ∘ P) F.smooth d n) x
  have hJet :
      smoothDirectionalJet d (fun w ↦ kernelLeftSlice F y (torusProjection4 1 w)) n x =
      smoothDirectionalJet (d, 0) (F.value ∘ P) n (x, z) := by
    simpa only [kernelLeftSlice, ContinuousMap.coe_mk, z, P, Function.comp_apply,
      ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add,
      torusProjection4_representative] using hAff
  change ‖smoothDirectionalJet d (fun w ↦ kernelLeftSlice F y (torusProjection4 1 w)) n x‖ ≤ _
  rw [hJet]
  exact nativeSmoothDirectionalJet_norm_le F (d, 0)
    (by change max ‖d‖ ‖(0 : Coordinates 4)‖ ≤ 1; simp [d, Pi.norm_single])
    n ⟨hx, nativeRepresentative_mem y⟩

private theorem nativeSingleRealMode_integral (F : C(UnitTorus, ℂ)) (hF : ∀ x, (F x).im = 0)
    (i : RealTorusMode) :
    (∫ x, (realTorusModeFn i x : ℂ) * F x) = (unitNativeRealFourierCoefficient F i : ℂ) := by
  let g (x : UnitTorus) := (realTorusModeFn i x : ℂ) * F x
  have hg : Integrable g := Continuous.integrable_of_hasCompactSupport
    ((Complex.continuous_ofReal.comp (continuous_realTorusModeFn i)).mul F.continuous)
    (HasCompactSupport.of_compactSpace _)
  have hIm : (∫ x, g x).im = 0 := by
    rw [show (∫ x, g x).im = ∫ x, (g x).im from (integral_im hg).symm]
    have hZero : (fun x ↦ (g x).im) = (fun _ ↦ 0) := by
      funext x
      simp [g, Complex.mul_im, hF]
    rw [hZero, integral_zero]
  have hRe : (∫ x, g x).re = unitNativeRealFourierCoefficient F i := by
    obtain ⟨k, b⟩ := i
    let f (x : UnitTorus) := conj (torusOperatorModeFn 1 k x) * F x
    have hf : Integrable f := Continuous.integrable_of_hasCompactSupport
      ((Complex.continuous_conj.comp (torusSmoothMode_continuous k)).mul F.continuous)
      (HasCompactSupport.of_compactSpace _)
    have hMode (x : UnitTorus) :
        torusOperatorModeFn 1 k x = torusFourierMonomial (L := 1) k x := by
      simp [torusOperatorModeFn, torusFourierMonomial]
    rw [show (∫ x, g x).re = ∫ x, (g x).re from (integral_re hg).symm]
    cases b
    · change _ = (∫ x, f x).re
      rw [show (∫ x, f x).re = ∫ x, (f x).re from (integral_re hf).symm]
      apply integral_congr_ae
      filter_upwards with x
      simp [g, f, hMode, realTorusModeFn, Complex.mul_re, hF]
    · change _ = -(∫ x, f x).im
      rw [show (∫ x, f x).im = ∫ x, (f x).im from (integral_im hf).symm, ← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      simp [g, f, hMode, realTorusModeFn, Complex.mul_re, Complex.mul_im, hF]
  change (∫ x, g x) = _
  symm
  simpa only [hRe, hIm, Complex.ofReal_zero, zero_mul, add_zero] using Complex.re_add_im (∫ x, g x)

private theorem nativeKernelFourierCoefficient_leftIntegral (F : UnitTorusNativeKernelTestSpace)
    (i j : RealTorusMode) : unitNativeProductRealFourierCoefficient F.value (i, j) =
      (∫ y : UnitTorus, (realTorusModeFn j y : ℂ) *
        (unitNativeRealFourierCoefficient (kernelLeftSlice F y) i : ℂ)).re := by
  let g (x : KernelTorus) := (realTorusModeFn i x.1 : ℂ) *
    (realTorusModeFn j x.2 : ℂ) * F.value x
  have hG : Continuous g := ((((Complex.continuous_ofReal.comp (continuous_realTorusModeFn i)).comp
    continuous_fst).mul ((Complex.continuous_ofReal.comp (continuous_realTorusModeFn j)).comp
      continuous_snd)).mul F.value.continuous)
  change (∫ x, g x ∂(volume : Measure UnitTorus).prod volume).re = _
  rw [integral_prod_symm g (hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [← nativeSingleRealMode_integral (kernelLeftSlice F y) (fun x ↦ F.im_zero (x, y)) i,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change _ * _ * F.value (x, y) = _ * (_ * F.value (x, y))
  ring

private theorem nativeKernelFourierCoefficient_leftBound
    (F : UnitTorusNativeKernelTestSpace) (j : Fin 4) (n : ℕ) (i l : RealTorusMode) :
    |periodicFrequency 1 i.1 j| ^ n * |unitNativeProductRealFourierCoefficient F.value (i, l)| ≤
      NativePeriodicTest.derivativeSeminorm n F * (periodMeasure4 1).real univ := by
  let s := |periodicFrequency 1 i.1 j| ^ n
  have hs : 0 ≤ s := pow_nonneg (abs_nonneg _) _
  let g (y : UnitTorus) :=
    (realTorusModeFn l y : ℂ) * (unitNativeRealFourierCoefficient (kernelLeftSlice F y) i : ℂ)
  have hDom : ∀ᵐ y ∂(volume : Measure UnitTorus),
      ‖(s : ℂ) * g y‖ ≤ NativePeriodicTest.derivativeSeminorm n F * (periodMeasure4 1).real univ := by
    apply Filter.Eventually.of_forall
    intro y
    have hReal : |unitNativeRealFourierCoefficient (kernelLeftSlice F y) i| ≤
        ‖unitNativeFourierCoefficient (kernelLeftSlice F y) i.1‖ := by
      rcases i with ⟨k, b⟩
      cases b
      · exact Complex.abs_re_le_norm _
      · simpa only [unitNativeRealFourierCoefficient, if_true, abs_neg] using
          Complex.abs_im_le_norm (unitNativeFourierCoefficient (kernelLeftSlice F y) k)
    calc
      _ = |realTorusModeFn l y| *
          (s * |unitNativeRealFourierCoefficient (kernelLeftSlice F y) i|) := by
        simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
        ring
      _ ≤ s * |unitNativeRealFourierCoefficient (kernelLeftSlice F y) i| :=
        mul_le_of_le_one_left (mul_nonneg hs (abs_nonneg _)) (abs_realTorusModeFn l y)
      _ ≤ s * ‖unitNativeFourierCoefficient (kernelLeftSlice F y) i.1‖ :=
        mul_le_mul_of_nonneg_left hReal hs
      _ ≤ _ := kernelLeftSlice_coeffBound F y j n i.1
  have h := norm_integral_le_of_norm_le_const hDom
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs] at h
  rw [nativeKernelFourierCoefficient_leftIntegral]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (∫ y, g y)) hs).trans
    (by simpa [Measure.real_def, torusVolume4] using h)

private def kernelLinearSwap : (Coordinates 4 × Coordinates 4) ≃ₗᵢ[ℝ]
    (Coordinates 4 × Coordinates 4) :=
  ⟨LinearEquiv.prodComm ℝ (Coordinates 4) (Coordinates 4), fun _ ↦ max_comm _ _⟩

private def kernelTestSwap (F : UnitTorusNativeKernelTestSpace) : UnitTorusNativeKernelTestSpace :=
  NativePeriodicTest.mk ⟨F.value ∘ Prod.swap, F.value.continuous.comp continuous_swap⟩
    (fun x ↦ F.im_zero x.swap) (F.smooth.comp (contDiff_snd.prodMk contDiff_fst))

private theorem kernelTestSwap_seminorm_le (F : UnitTorusNativeKernelTestSpace) (n : ℕ) :
    NativePeriodicTest.derivativeSeminorm n (kernelTestSwap F) ≤
      NativePeriodicTest.derivativeSeminorm n F := by
  have hNonneg : 0 ≤ NativePeriodicTest.derivativeSeminorm n F := apply_nonneg _ _
  refine NativePeriodicTest.derivativeSeminorm_le n _ hNonneg fun x hx ↦ ?_
  let P (z : Coordinates 4 × Coordinates 4) :=
    (torusProjection4 1 z.1, torusProjection4 1 z.2)
  change ‖iteratedFDeriv ℝ n ((F.value ∘ P) ∘ kernelLinearSwap) x‖ ≤ _
  rw [kernelLinearSwap.norm_iteratedFDeriv_comp_right]
  exact F.norm_derivative_le n (show x.swap ∈ torusNativeProductCell from ⟨hx.2, hx.1⟩)

private theorem nativeKernelFourierCoefficient_swap (F : UnitTorusNativeKernelTestSpace)
    (i j : RealTorusMode) :
    unitNativeProductRealFourierCoefficient (kernelTestSwap F).value (j, i) =
      unitNativeProductRealFourierCoefficient F.value (i, j) := by
  let g (x : KernelTorus) := (realTorusModeFn i x.1 : ℂ) * (realTorusModeFn j x.2 : ℂ) * F.value x
  change (∫ x : KernelTorus, (realTorusModeFn j x.1 : ℂ) * (realTorusModeFn i x.2 : ℂ) *
    F.value x.swap ∂(volume : Measure UnitTorus).prod volume).re =
      (∫ x, g x ∂(volume : Measure UnitTorus).prod volume).re
  congr 1
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
    (integral_prod_swap (μ := (volume : Measure UnitTorus)) (ν := volume) g)
  exact congrArg (· * F.value x.swap) (mul_comm _ _)

private theorem nativeKernelFourierCoefficient_rightBound
    (F : UnitTorusNativeKernelTestSpace) (j : Fin 4) (n : ℕ) (i l : RealTorusMode) :
    |periodicFrequency 1 l.1 j| ^ n * |unitNativeProductRealFourierCoefficient F.value (i, l)| ≤
      NativePeriodicTest.derivativeSeminorm n F * (periodMeasure4 1).real univ := by
  have h := nativeKernelFourierCoefficient_leftBound (kernelTestSwap F) j n l i
  rw [nativeKernelFourierCoefficient_swap] at h
  exact h.trans (mul_le_mul_of_nonneg_right (kernelTestSwap_seminorm_le F n) ENNReal.toReal_nonneg)

private theorem nativeKernelFourierCoefficient_norm_bound (F : UnitTorusNativeKernelTestSpace)
    (n : ℕ) (p : RealTorusMode × RealTorusMode) :
    unitTorusKernelWeight p ^ n * |unitNativeProductRealFourierCoefficient F.value p| ≤
      (25 ^ n * (periodMeasure4 1).real univ) *
        ({0, 4 * n} : Finset ℕ).sup NativePeriodicTest.derivativeSeminorm F := by
  obtain ⟨k, l⟩ := p
  let q := ({0, 4 * n} : Finset ℕ).sup NativePeriodicTest.derivativeSeminorm F
  let freq (s : Bool × Fin 4) := periodicFrequency 1 (if s.1 then l.1 else k.1) s.2
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Bool × Fin 4))
    (fun p ↦ |freq p|) Finset.univ_nonempty
  let r := max 1 |freq i|
  have hr : 1 ≤ r := le_max_left _ _
  have hFreq (i : Bool × Fin 4) : |freq i| ≤ r :=
    (hi i (Finset.mem_univ _)).trans (le_max_right _ _)
  have hW : unitTorusKernelWeight (k, l) ≤ 25 * r ^ 4 := by
    calc
      _ ≤ (5 * r ^ 2) * (5 * r ^ 2) :=
        mul_le_mul (unitTorusModeWeight_max_le k.1 r hr (fun j ↦ hFreq (false, j)) k.2)
          (unitTorusModeWeight_max_le l.1 r hr (fun j ↦ hFreq (true, j)) l.2)
          (zero_le_one.trans (one_le_unitTorusModeWeight _)) (by positivity)
      _ = _ := by ring
  have hLe (i : ℕ) (hi : i ∈ ({0, 4 * n} : Finset ℕ)) :
      NativePeriodicTest.derivativeSeminorm i F ≤ q :=
    (Finset.le_sup (f := NativePeriodicTest.derivativeSeminorm) hi) F
  have hR : r ^ (4 * n) * |unitNativeProductRealFourierCoefficient F.value (k, l)| ≤
      q * (periodMeasure4 1).real univ := by
    rcases le_total |freq i| 1 with h | h
    · rw [show r = 1 from max_eq_left h, one_pow, one_mul]
      have hZero := nativeKernelFourierCoefficient_leftBound F 0 0 k l
      rw [pow_zero, one_mul] at hZero
      exact hZero.trans (mul_le_mul_of_nonneg_right (hLe 0 (by simp)) ENNReal.toReal_nonneg)
    · rw [show r = |freq i| from max_eq_right h]
      have hN := mul_le_mul_of_nonneg_right (hLe (4 * n) (by simp))
        (show 0 ≤ (periodMeasure4 1).real univ from ENNReal.toReal_nonneg)
      rcases i with ⟨b, j⟩
      cases b
      · exact (nativeKernelFourierCoefficient_leftBound F j (4 * n) k l).trans hN
      · exact (nativeKernelFourierCoefficient_rightBound F j (4 * n) k l).trans hN
  calc
    _ ≤ (25 * r ^ 4) ^ n * |unitNativeProductRealFourierCoefficient F.value (k, l)| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans (one_le_unitTorusKernelWeight _)) hW _) (abs_nonneg _)
    _ = 25 ^ n * (r ^ (4 * n) * |unitNativeProductRealFourierCoefficient F.value (k, l)|) := by
      rw [mul_pow, pow_mul r 4 n, mul_assoc]
    _ ≤ 25 ^ n * (q * (periodMeasure4 1).real univ) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by change _ = (25 ^ n * (periodMeasure4 1).real univ) * q; ring

private def kernelNativeMode (p : RealTorusMode × RealTorusMode) : C(KernelTorus, ℂ) :=
  ⟨fun x ↦ (realTorusModeFn p.1 x.1 : ℂ) * (realTorusModeFn p.2 x.2 : ℂ),
    ((Complex.continuous_ofReal.comp (continuous_realTorusModeFn p.1)).comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp (continuous_realTorusModeFn p.2)).comp continuous_snd)⟩

private def kernelNativeCoordinateLinear :
    UnitTorusNativeKernelTestSpace →ₗ[ℝ] (RealTorusMode × RealTorusMode → ℝ) where
  toFun F := unitNativeProductRealFourierCoefficient F.value
  map_add' F H := by
    funext p
    let m := kernelNativeMode p
    have h (G : UnitTorusNativeKernelTestSpace) :
        Integrable (fun x ↦ m x * G.value x) :=
      (m.continuous.mul G.value.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change (∫ x, m x * (F.value x + H.value x)).re =
      (∫ x, m x * F.value x).re + (∫ x, m x * H.value x).re
    simp_rw [mul_add]
    rw [integral_add (h F) (h H), Complex.add_re]
  map_smul' c F := by
    funext p
    let m := kernelNativeMode p
    have h : (∫ x, m x * ((c : ℂ) * F.value x)) =
        (c : ℂ) * ∫ x, m x * F.value x := by
      calc
        _ = ∫ x, (c : ℂ) * (m x * F.value x) :=
          integral_congr_ae (.of_forall fun x ↦ mul_left_comm _ _ _)
        _ = _ := integral_const_mul _ _
    change (∫ x, m x * (c • F.value x)).re = c * (∫ x, m x * F.value x).re
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    calc
      _ = ((c : ℂ) * ∫ x, m x * F.value x).re := congrArg Complex.re h
      _ = _ := by simp [Complex.mul_re]

private theorem summable_kernelInverseWeight :
    Summable (fun i ↦ (unitTorusKernelWeight i ^ 4)⁻¹) :=
  (ENNReal.summable_toReal unitTorusKernelWeight_inverse_sum.ne).congr fun i ↦ by
    rw [ENNReal.toReal_ofReal (sq_nonneg _), inv_pow, ← pow_mul]

def unitNativeKernelFourierAnalysis :
    UnitTorusNativeKernelTestSpace →L[ℝ] RapidCoefficientSpace unitTorusKernelWeight := by
  let A := kernelNativeCoordinateLinear
  have hA (F : UnitTorusNativeKernelTestSpace) (n : ℕ) :
      Summable (fun i ↦ unitTorusKernelWeight i ^ n * |A F i|) :=
    unitNativeProductRealFourierCoefficient_summable F.value F.smooth n
  let L := FourierDistribution.analysisLinear unitTorusKernelWeight one_le_unitTorusKernelWeight A hA
  refine ⟨L, Seminorm.continuous_from_bounded NativePeriodicTest.withSeminorms
    (rapidCoefficient_withSeminorms unitTorusKernelWeight) L ?_⟩
  refine FourierDistribution.analysisBound_of_weightedSup _ _ summable_kernelInverseWeight _ _
    _ fun n ↦ ?_
  refine ⟨{0, 4 * n}, ⟨25 ^ n * (periodMeasure4 1).real univ, by positivity⟩, ?_⟩
  exact fun F i ↦ nativeKernelFourierCoefficient_norm_bound F n i

@[simp]
theorem unitNativeKernelFourierAnalysis_coeff (F : UnitTorusNativeKernelTestSpace)
    (p : RealTorusMode × RealTorusMode) :
    (unitNativeKernelFourierAnalysis F).1 0 p = unitNativeProductRealFourierCoefficient F.value p := by
  change unitTorusKernelWeight p ^ (0 : ℕ) * _ = _
  rw [pow_zero, one_mul]
  rfl

def unitTorusNativeStrongKernel (d : UnitTorusKernelDistribution) :
    UnitTorusNativeKernelTestSpace →L[ℝ] ℝ :=
  (FourierDistribution.toStrongDual one_le_unitTorusKernelWeight d).comp unitNativeKernelFourierAnalysis

theorem continuous_unitTorusNativeStrongKernel : Continuous unitTorusNativeStrongKernel :=
  (ContinuousLinearMap.precomp ℝ unitNativeKernelFourierAnalysis).continuous.comp
    (FourierDistribution.continuous_toStrongDual one_le_unitTorusKernelWeight summable_kernelInverseWeight)

@[simp]
theorem unitTorusNativeStrongKernel_apply (d : UnitTorusKernelDistribution)
    (F : UnitTorusNativeKernelTestSpace) :
    unitTorusNativeStrongKernel d F = d.pair (unitNativeProductTest F.value F.smooth) := by
  change (∑' i, d.coeff i * (unitNativeKernelFourierAnalysis F).1 0 i) = _
  simp only [unitNativeKernelFourierAnalysis_coeff, FourierDistribution.pair]
  rfl

/-- Realizations in the strong duals of the native smooth test spaces on
the torus and on the whole product torus. -/
def unitTorusJointNativeStrongDistribution (d : UnitTorusJointDistribution) :
    (UnitTorusNativeTestSpace →L[ℝ] ℝ) × (UnitTorusNativeKernelTestSpace →L[ℝ] ℝ) :=
  (unitTorusNativeStrongDistribution d.1, unitTorusNativeStrongKernel d.2.1)

theorem continuous_unitTorusJointNativeStrongDistribution :
    Continuous unitTorusJointNativeStrongDistribution :=
  (continuous_unitTorusNativeStrongDistribution.comp continuous_fst).prodMk
    (continuous_unitTorusNativeStrongKernel.comp (continuous_subtype_val.comp continuous_snd))

private theorem norm_iteratedFDeriv_rapidModeSeries {I : Type*} (w : I → ℝ)
    (hw : ∀ i, 1 ≤ w i) (A : ℕ → ℝ) (u : RapidCoefficientSpace w) (mode : I → E → ℝ)
    (hMode : ∀ i, ContDiff ℝ ∞ (mode i))
    (hDerivative : ∀ n i x, ‖iteratedFDeriv ℝ n (mode i) x‖ ≤ A n * w i ^ n)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y ↦ ((∑' i, u.1 0 i * mode i y : ℝ) : ℂ)) x‖ ≤
      A n * rapidCoefficientSeminorm w n u := by
  let t (i : I) (y : E) := u.1 0 i • mode i y
  let B (m : ℕ) (i : I) := A m * (w i ^ m * |u.1 0 i|)
  have hp (m : ℕ) : HasSum (B m) (A m * rapidCoefficientSeminorm w m u) :=
    ((rapidCoefficient_norm_hasSum u m).mul_left (A m)).congr_fun fun i ↦ by
      rw [u.property m i, norm_mul, Real.norm_of_nonneg
        (pow_nonneg (zero_le_one.trans (hw i)) _), Real.norm_eq_abs]
  have ht (i : I) : ContDiff ℝ ∞ (t i) := (hMode i).const_smul _
  have hTerm (m : ℕ) (i : I) (y : E) : ‖iteratedFDeriv ℝ m (t i) y‖ ≤ B m i := by
    rw [show iteratedFDeriv ℝ m (t i) y = u.1 0 i • iteratedFDeriv ℝ m (mode i) y from
      iteratedFDeriv_const_smul_apply' (a := u.1 0 i)
        ((hMode i).of_le (nat_le_smooth m)).contDiffAt]
    refine (norm_smul_le (u.1 0 i) (iteratedFDeriv ℝ m (mode i) y)).trans ?_
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |u.1 0 i| * (A m * w i ^ m) :=
        mul_le_mul_of_nonneg_left (hDerivative m i y) (abs_nonneg _)
      _ = _ := by dsimp only [B]; ring
  let S (x : E) := ∑' i, t i x
  have hS : ContDiff ℝ ∞ S := contDiff_tsum ht (fun m _ ↦ (hp m).summable)
    (fun m i x _ ↦ hTerm m i x)
  have hReal : ‖iteratedFDeriv ℝ n S x‖ ≤ A n * rapidCoefficientSeminorm w n u := by
    rw [show iteratedFDeriv ℝ n S x = ∑' i, iteratedFDeriv ℝ n (t i) x from
      iteratedFDeriv_tsum_apply ht (fun m _ ↦ (hp m).summable) (fun m i y _ ↦ hTerm m i y)
        le_top x]
    have hs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (iteratedFDeriv ℝ n (t i) x))
      (fun i ↦ hTerm n i x) (hp n).summable
    exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun i ↦ hTerm n i x)
      (hp n).summable).trans_eq (hp n).tsum_eq)
  have hCLM : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  change ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ S) x‖ ≤ _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left ((hS.of_le (nat_le_smooth n)).contDiffAt) le_rfl]
  exact (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hCLM).trans hReal)

private abbrev KernelRapid := RapidCoefficientSpace unitTorusKernelWeight

private def kernelSynthesisValue (u : KernelRapid) : C(KernelTorus, ℂ) :=
  let F := unitNativeKernelFourierSynthesis
    (FourierDistribution.rapidTestOfCoefficient unitTorusKernelWeight one_le_unitTorusKernelWeight u)
  ⟨fun x ↦ (F x : ℂ), Complex.continuous_ofReal.comp F.continuous⟩

private theorem summable_kernelSynthesisTerm (u : KernelRapid) (x : KernelTorus) :
    Summable (fun p ↦ u.1 0 p * (realTorusModeFn p.1 x.1 * realTorusModeFn p.2 x.2)) := by
  have h : Summable (fun p ↦ |u.1 0 p|) := by
    simpa only [Real.norm_eq_abs] using (rapidCoefficient_norm_hasSum u 0).summable
  refine Summable.of_norm_bounded _ h fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (mul_le_one₀ (abs_realTorusModeFn p.1 x.1) (abs_nonneg _) (abs_realTorusModeFn p.2 x.2))

private def kernelSynthesisLinear : KernelRapid →ₗ[ℝ] UnitTorusNativeKernelTestSpace where
  toFun u := NativePeriodicTest.mk (kernelSynthesisValue u)
    (fun _ ↦ Complex.ofReal_im _)
    (Complex.ofRealCLM.contDiff.comp (contDiff_unitNativeKernelFourierSynthesis _))
  map_add' u v := by
    apply NativePeriodicTest.ext
    intro x
    let m (p : RealTorusMode × RealTorusMode) := realTorusModeFn p.1 x.1 * realTorusModeFn p.2 x.2
    change ((∑' p, (u.1 0 p + v.1 0 p) * m p : ℝ) : ℂ) =
      ((∑' p, u.1 0 p * m p : ℝ) : ℂ) + ((∑' p, v.1 0 p * m p : ℝ) : ℂ)
    simp only [add_mul, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal ((summable_kernelSynthesisTerm u x).tsum_add
      (summable_kernelSynthesisTerm v x))
  map_smul' c u := by
    apply NativePeriodicTest.ext
    intro x
    let m (p : RealTorusMode × RealTorusMode) := realTorusModeFn p.1 x.1 * realTorusModeFn p.2 x.2
    change ((∑' p, c * u.1 0 p * m p : ℝ) : ℂ) = c • ((∑' p, u.1 0 p * m p : ℝ) : ℂ)
    simp only [mul_assoc, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, ← Complex.ofReal_mul]
    simpa only [Complex.ofReal_mul] using
      congrArg Complex.ofReal ((summable_kernelSynthesisTerm u x).tsum_mul_left c)

private theorem kernelSynthesisDerivativeBound (n : ℕ) (u : KernelRapid) :
    NativePeriodicTest.derivativeSeminorm n (kernelSynthesisLinear u) ≤
      8 ^ n * rapidCoefficientSeminorm unitTorusKernelWeight n u := by
  let m (p : RealTorusMode × RealTorusMode) (z : Coordinates 4 × Coordinates 4) :=
    realTorusModeFn p.1 (torusProjection4 1 z.1) * realTorusModeFn p.2 (torusProjection4 1 z.2)
  have hr : 0 ≤ (8 : ℝ) ^ n * rapidCoefficientSeminorm unitTorusKernelWeight n u :=
    mul_nonneg (by positivity) (apply_nonneg _ _)
  refine NativePeriodicTest.derivativeSeminorm_le n _ hr fun x _ ↦ ?_
  change ‖iteratedFDeriv ℝ n (fun z ↦ ((∑' p, u.1 0 p * m p z : ℝ) : ℂ)) x‖ ≤ _
  exact norm_iteratedFDeriv_rapidModeSeries unitTorusKernelWeight one_le_unitTorusKernelWeight
    (fun m ↦ 8 ^ m) u m contDiff_realTorusTensorModeFn_lift
    norm_iteratedFDeriv_realTorusTensorModeFn_lift n x

def unitNativeKernelFourierSynthesisCLM : KernelRapid →L[ℝ] UnitTorusNativeKernelTestSpace := by
  refine ⟨kernelSynthesisLinear, Seminorm.continuous_from_bounded
    (rapidCoefficient_withSeminorms unitTorusKernelWeight) NativePeriodicTest.withSeminorms
      kernelSynthesisLinear ?_⟩
  intro n
  refine ⟨{n}, 8 ^ n, ?_⟩
  rw [Finset.sup_singleton]
  exact kernelSynthesisDerivativeBound n

theorem unitNativeKernelFourierSynthesisCLM_analysis (F : UnitTorusNativeKernelTestSpace) :
    unitNativeKernelFourierSynthesisCLM (unitNativeKernelFourierAnalysis F) = F := by
  apply NativePeriodicTest.ext
  intro x
  have ht : FourierDistribution.rapidTestOfCoefficient _ one_le_unitTorusKernelWeight
      (unitNativeKernelFourierAnalysis F) = unitNativeProductTest F.value F.smooth := by
    apply Subtype.ext
    funext p
    exact unitNativeKernelFourierAnalysis_coeff F p
  change ((unitNativeKernelFourierSynthesis (FourierDistribution.rapidTestOfCoefficient _
    one_le_unitTorusKernelWeight (unitNativeKernelFourierAnalysis F)) x : ℝ) : ℂ) = F.value x
  rw [ht]
  exact unitNativeKernelFourierSynthesis_fourier F.value F.smooth F.im_zero x

abbrev UnitTorusCanonicalKernelCoefficientSpace := LinearMap.range unitNativeKernelFourierAnalysis.toLinearMap

/-- The native derivative topology and the rapid topology agree on the
canonical coefficient range for the whole product torus. -/
def unitNativeKernelFourierAnalysisEquiv :
    UnitTorusNativeKernelTestSpace ≃L[ℝ] UnitTorusCanonicalKernelCoefficientSpace where
  toLinearEquiv :=
    { toFun := fun F ↦ ⟨unitNativeKernelFourierAnalysis F, ⟨F, rfl⟩⟩
      invFun := fun a ↦ unitNativeKernelFourierSynthesisCLM a.1
      left_inv := unitNativeKernelFourierSynthesisCLM_analysis
      right_inv := by
        rintro ⟨_, F, rfl⟩
        apply Subtype.ext
        exact congrArg unitNativeKernelFourierAnalysis (unitNativeKernelFourierSynthesisCLM_analysis F)
      map_add' := fun F H ↦ Subtype.ext (map_add unitNativeKernelFourierAnalysis F H)
      map_smul' := fun c F ↦ Subtype.ext (map_smul unitNativeKernelFourierAnalysis c F) }
  continuous_toFun := unitNativeKernelFourierAnalysis.continuous.subtype_mk _
  continuous_invFun := unitNativeKernelFourierSynthesisCLM.continuous.comp continuous_subtype_val

/-- Negating the frequency preserves the cosine and negates the sine. -/
def unitTorusModeParity (b : Bool) : ℝ := if b then -1 else 1

theorem realTorusModeFn_frequency_neg (k : Grid 4) (b : Bool) (x : UnitTorus) :
    realTorusModeFn (-k, b) x = unitTorusModeParity b * realTorusModeFn (k, b) x := by
  cases b <;> simp [realTorusModeFn, unitTorusModeParity, torusFourierMonomial_neg]

theorem unitNativeFourierAnalysis_parity (F : UnitTorusNativeTestSpace) (k : Grid 4) (b : Bool) :
    (unitNativeFourierAnalysis F).1 0 (-k, b) =
      unitTorusModeParity b * (unitNativeFourierAnalysis F).1 0 (k, b) := by
  rw [unitNativeFourierAnalysis_coeff, unitNativeFourierAnalysis_coeff]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← nativeSingleRealMode_integral F.value F.im_zero,
    ← nativeSingleRealMode_integral F.value F.im_zero, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [realTorusModeFn_frequency_neg, Complex.ofReal_mul, mul_assoc]

theorem unitNativeKernelFourierAnalysis_left_parity (F : UnitTorusNativeKernelTestSpace)
    (k : Grid 4) (b : Bool) (j : RealTorusMode) :
    (unitNativeKernelFourierAnalysis F).1 0 ((-k, b), j) =
      unitTorusModeParity b * (unitNativeKernelFourierAnalysis F).1 0 ((k, b), j) := by
  rw [unitNativeKernelFourierAnalysis_coeff, unitNativeKernelFourierAnalysis_coeff,
    nativeKernelFourierCoefficient_leftIntegral, nativeKernelFourierCoefficient_leftIntegral]
  have h (y : UnitTorus) : unitNativeRealFourierCoefficient (kernelLeftSlice F y) (-k, b) =
      unitTorusModeParity b * unitNativeRealFourierCoefficient (kernelLeftSlice F y) (k, b) := by
    let f : UnitTorusNativeTestSpace := NativePeriodicTest.mk (kernelLeftSlice F y)
      (fun x ↦ F.im_zero (x, y)) (kernelLeftSlice_contDiff F y)
    simpa only [unitNativeFourierAnalysis_coeff] using unitNativeFourierAnalysis_parity f k b
  let g (y : UnitTorus) :=
    (realTorusModeFn j y : ℂ) * (unitNativeRealFourierCoefficient (kernelLeftSlice F y) (k, b) : ℂ)
  have hInt : (∫ y : UnitTorus, (realTorusModeFn j y : ℂ) *
      (unitNativeRealFourierCoefficient (kernelLeftSlice F y) (-k, b) : ℂ)) =
      (unitTorusModeParity b : ℂ) * ∫ y, g y := by
    calc
      _ = ∫ y, (unitTorusModeParity b : ℂ) * g y := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [g, h, Complex.ofReal_mul]
        exact mul_left_comm _ _ _
      _ = _ := integral_const_mul _ _
  rw [hInt]
  simp [g, Complex.mul_re]

theorem unitNativeKernelFourierAnalysis_right_parity (F : UnitTorusNativeKernelTestSpace)
    (i : RealTorusMode) (l : Grid 4) (b : Bool) :
    (unitNativeKernelFourierAnalysis F).1 0 (i, (-l, b)) =
      unitTorusModeParity b * (unitNativeKernelFourierAnalysis F).1 0 (i, (l, b)) := by
  have h := unitNativeKernelFourierAnalysis_left_parity (kernelTestSwap F) l b i
  simpa only [unitNativeKernelFourierAnalysis_coeff, nativeKernelFourierCoefficient_swap] using h

end FixedMass
