import PAM4D.SpatialProfiles

open Filter MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

/-- Independent heat smoothing of the actual finite array of endpoints. -/
def compactEndpointSmoothing4 {n : ℕ} (L t : ℝ) [Fact (0 < L)]
    (F : (Fin n → PAMTorus L) → ℂ) (x : Fin n → PAMTorus L) : ℂ :=
  ∫ y, (∏ j, (compactTorusHeat4 L t (x j - y j) : ℂ)) * F y

def compactEndpointMeasureSmoothing4 {n : ℕ} (L t : ℝ) [Fact (0 < L)]
    (μ : Measure (Fin n → PAMTorus L)) (F : (Fin n → PAMTorus L) → ℂ)
    (x : Fin n → PAMTorus L) : ℂ :=
  ∫ y, (∏ j, (compactTorusHeat4 L t (x j - y j) : ℂ)) * F y ∂μ

/-- Exact transport when the radii of the independent endpoint heat
    smoothings are increased. The first smoothing can act on a finite
    measure with a bounded complex amplitude, including a diagonal law. -/
theorem compactEndpointSmoothing4_measure_semigroup {n : ℕ} (L : ℝ) [hL : Fact (0 < L)]
    (μ : Measure (Fin n → PAMTorus L)) [IsFiniteMeasure μ] {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (F : (Fin n → PAMTorus L) → ℂ) (hF : Measurable F)
    {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) (x : Fin n → PAMTorus L) :
    compactEndpointSmoothing4 L s (compactEndpointMeasureSmoothing4 L t μ F) x =
      compactEndpointMeasureSmoothing4 L (s + t) μ F x := by
  let Z := Fin n → PAMTorus L
  let p (r : ℝ) (u : PAMTorus L) : ℂ := compactTorusHeat4 L r u
  let K (r : ℝ) (x y : Z) := ∏ j, p r (x j - y j)
  have hp (r : ℝ) : Measurable (p r) := Complex.continuous_ofReal.measurable.comp
    (compactTorusHeat4_measurable L r)
  have hK (r : ℝ) : Measurable (Function.uncurry (K r)) := by
    apply Finset.measurable_prod
    intro j _
    have h₁ : Measurable (fun q : Z × Z => q.1 j) := (measurable_pi_apply j).comp measurable_fst
    have h₂ : Measurable (fun q : Z × Z => q.2 j) := (measurable_pi_apply j).comp measurable_snd
    exact (hp r).comp (h₁.sub h₂)
  obtain ⟨C, hC, hKernel⟩ := periodHeat4Real_uniform
  let D (r : ℝ) := C * (r⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hD (r : ℝ) : 0 ≤ D r := by dsimp [D]; positivity
  have hKBound (r : ℝ) (hr : 0 < r) (u v : Z) : ‖K r u v‖ ≤ D r ^ n := by
    simp only [K, norm_prod]
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
      (g := fun _ => D r)
      (fun j _ => norm_nonneg (p r (u j - v j))) (fun j _ => by
        change ‖(compactTorusHeat4 L r (u j - v j) : ℂ)‖ ≤ _
        rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 L r (u j - v j) from
          periodHeat4Real_nonneg L r (torusRepresentative4 L (u j - v j)))]
        exact hKernel hL.out hr _)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  let G (q : Z × Z) := (K s x q.1 * K t q.1 q.2) * F q.2
  have hG : Measurable G := (((hK s).comp (measurable_const.prodMk measurable_fst)).mul (hK t)).mul
    (hF.comp measurable_snd)
  have hGI : Integrable G ((volume : Measure Z).prod μ) := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hG.aestronglyMeasurable
      (D s ^ n * D t ^ n * B) ?_)
    exact .of_forall fun q => by
      simp only [G, norm_mul]
      exact mul_le_mul (mul_le_mul (hKBound s hs _ _) (hKBound t ht _ _) (norm_nonneg _)
        (pow_nonneg (hD s) _)) (hB _) (by positivity) (by positivity)
  have hComp (z : Z) : (∫ y : Z, K s x y * K t y z) = K (s + t) x z := by
    have hSingle (j : Fin n) :
        (∫ y : PAMTorus L, p s (x j - y) * p t (y - z j)) = p (s + t) (x j - z j) := by
      simp only [p, ← Complex.ofReal_mul, integral_complex_ofReal, compactTorusHeat4_semigroup L hs ht]
    calc
      _ = ∫ y : Z, ∏ j, p s (x j - y j) * p t (y j - z j) := by simp only [K, Finset.prod_mul_distrib]
      _ = ∏ j, ∫ y : PAMTorus L, p s (x j - y) * p t (y - z j) :=
        integral_fintype_prod_eq_prod (Fin n) (fun j y => p s (x j - y) * p t (y - z j))
      _ = _ := by simp only [K, hSingle]
  calc
    _ = ∫ y : Z, ∫ z : Z, G (y, z) ∂μ := by
      unfold compactEndpointSmoothing4 compactEndpointMeasureSmoothing4
      apply integral_congr_ae
      exact .of_forall fun y => by
        change K s x y * (∫ z : Z, K t y z * F z ∂μ) = ∫ z : Z, (K s x y * K t y z) * F z ∂μ
        simp only [mul_assoc]
        exact (integral_const_mul (μ := μ) (K s x y) (fun z : Z => K t y z * F z)).symm
    _ = ∫ z : Z, (∫ y : Z, G (y, z)) ∂μ := integral_integral_swap hGI
    _ = _ := by
      change (∫ z : Z, (∫ y : Z, G (y, z)) ∂μ) = ∫ z : Z, K (s + t) x z * F z ∂μ
      apply integral_congr_ae
      exact .of_forall fun z => by
        change (∫ y : Z, G (y, z)) = K (s + t) x z * F z
        simp only [G, integral_mul_const, hComp]

theorem compactEndpointSmoothing4_semigroup {n : ℕ} (L : ℝ) [Fact (0 < L)] {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (F : (Fin n → PAMTorus L) → ℂ) (hF : Measurable F)
    {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) (x : Fin n → PAMTorus L) :
    compactEndpointSmoothing4 L s (compactEndpointSmoothing4 L t F) x =
      compactEndpointSmoothing4 L (s + t) F x :=
  compactEndpointSmoothing4_measure_semigroup L volume hs ht F hF hB x

private theorem compactTuple_translate_preserving {n : ℕ} {L : ℝ} [Fact (0 < L)]
    (a : PAMTorus L) :
    MeasurePreserving (MeasurableEquiv.addLeft (fun _ : Fin n => a)) :=
  volume_preserving_pi (fun _ => measurePreserving_add_left volume a)

theorem compactEndpointSmoothing4_stationary {n : ℕ} (L t : ℝ) [Fact (0 < L)]
    (F : (Fin n → PAMTorus L) → ℂ) (hF : ∀ a z, F (fun j => a + z j) = F z)
    (a : PAMTorus L) (x : Fin n → PAMTorus L) :
    compactEndpointSmoothing4 L t F (fun j => a + x j) = compactEndpointSmoothing4 L t F x := by
  unfold compactEndpointSmoothing4
  have h := (compactTuple_translate_preserving (n := n) a).integral_comp'
    (fun z => (∏ j, (compactTorusHeat4 L t (a + x j - z j) : ℂ)) * F z)
  refine h.symm.trans ?_
  apply integral_congr_ae
  exact .of_forall fun z => by
    change (∏ j, (compactTorusHeat4 L t (a + x j - (a + z j)) : ℂ)) * F (fun j => a + z j) = _
    simp only [add_sub_add_left_eq_sub, hF]

/-- Anchor the stationary endpoint array at zero. Independent endpoint
    smoothing becomes convolution of the exact relative Gaussian density
    with the original profile. -/
theorem compactEndpointSmoothing4_relative_profile {n : ℕ} (L : ℝ) [hL : Fact (0 < L)]
    {t B : ℝ} (ht : 0 < t) (f : (Fin n → PAMTorus L) → ℂ) (hf : Measurable f)
    (hB : ∀ z, ‖f z‖ ≤ B) (x : Fin n → PAMTorus L) :
    compactEndpointSmoothing4 L t (fun z => f (fun j : Fin n => z j.succ - z 0))
      (Fin.cons 0 x) =
      ∫ z : Fin n → PAMTorus L, (compactDiagonalProfile4 L t (x - z) : ℂ) * f z := by
  let Z := Fin n → PAMTorus L
  let p (z : PAMTorus L) : ℂ := compactTorusHeat4 L t z
  let e : (Fin (n + 1) → PAMTorus L) ≃ᵐ (PAMTorus L × Z) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => PAMTorus L) 0
  have he : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => PAMTorus L) 0).symm
  have heq (q : PAMTorus L × (Fin n → PAMTorus L)) : e.symm q = Fin.cons q.1 q.2 := by
    simp [e, Z, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
  let G (q : PAMTorus L × Z) :=
    (p (-q.1) * ∏ j, p (x j - q.2 j)) * f (fun j => q.2 j - q.1)
  let H (q : PAMTorus L × Z) :=
    (p q.1 * ∏ j, p (x j - q.2 j - q.1)) * f q.2
  have hp : Measurable p := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L t)
  have hAt (j : Fin n) : Measurable (fun q : PAMTorus L × Z => q.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hG : Measurable G := ((hp.comp measurable_fst.neg).mul
    (Finset.measurable_prod _ fun j _ => hp.comp (measurable_const.sub (hAt j)))).mul
    (hf.comp (measurable_pi_lambda _ fun j => (hAt j).sub measurable_fst))
  have hH : Measurable H := ((hp.comp measurable_fst).mul
    (Finset.measurable_prod _ fun j _ => hp.comp ((measurable_const.sub (hAt j)).sub measurable_fst))).mul
    (hf.comp measurable_snd)
  obtain ⟨C, hC, hKernel⟩ := periodHeat4Real_uniform
  let D := C * (t⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hPB (z : PAMTorus L) : ‖p z‖ ≤ D := by
    change ‖(compactTorusHeat4 L t z : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 L t z from
      periodHeat4Real_nonneg L t (torusRepresentative4 L z))]
    exact hKernel hL.out ht _
  have hBound (a : PAMTorus L) (z : Fin n → PAMTorus L) (b : Z) :
      ‖(p a * ∏ j, p (z j)) * f b‖ ≤ D * D ^ n * B := by
    simp only [norm_mul, norm_prod]
    have hProd := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
      (fun j _ => norm_nonneg (p (z j))) (fun j _ => hPB (z j))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hProd
    exact mul_le_mul (mul_le_mul (hPB a) hProd (by positivity) hD) (hB b) (by positivity) (by positivity)
  have hGI : Integrable G ((volume : Measure (PAMTorus L)).prod volume) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hG.aestronglyMeasurable (D * D ^ n * B)
      (.of_forall fun q => hBound _ _ _))
  have hHI : Integrable H ((volume : Measure (PAMTorus L)).prod volume) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hH.aestronglyMeasurable (D * D ^ n * B)
      (.of_forall fun q => hBound _ _ _))
  let g (z : Fin (n + 1) → PAMTorus L) :=
    (∏ j, p ((Fin.cons (α := fun _ => PAMTorus L) 0 x) j - z j)) * f (fun j : Fin n => z j.succ - z 0)
  change (∫ z, g z) = _
  rw [← he.integral_comp' g]
  have hChange (q : PAMTorus L × Z) : g (e.symm q) = G q := by
    simp only [g, G, heq, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_sub]
  simp_rw [hChange]
  calc
    _ = ∫ a : PAMTorus L, ∫ z : Z, G (a, z) := integral_prod G hGI
    _ = ∫ a : PAMTorus L, ∫ z : Z, H (a, z) := by
      apply integral_congr_ae
      exact .of_forall fun a => by
        change (∫ z : Z, G (a, z)) = ∫ z : Z, H (a, z)
        refine ((compactTuple_translate_preserving (n := n) a).integral_comp' (fun z => G (a, z))).symm.trans ?_
        apply integral_congr_ae
        exact .of_forall fun z => by
          change G (a, fun j => a + z j) = H (a, z)
          have h₁ : (fun j => a + z j - a) = z := by
            funext j
            abel
          have h₂ (j : Fin n) : x j - (a + z j) = x j - z j - a := by abel
          simp only [G, H, h₁, h₂, p, compactTorusHeat4_even]
    _ = ∫ z : Z, ∫ a : PAMTorus L, H (a, z) := integral_integral_swap hHI
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun z => by
        change (∫ a : PAMTorus L, H (a, z)) = (compactDiagonalProfile4 L t (x - z) : ℂ) * f z
        simp only [H, p, compactDiagonalProfile4, Pi.sub_apply, Complex.ofReal_mul, Complex.ofReal_prod,
          ← integral_complex_ofReal, integral_mul_const]
        rfl

def compactFullDiagonal4 (n : ℕ) (L : ℝ) [Fact (0 < L)] : Measure (Fin n → PAMTorus L) :=
  (volume : Measure (PAMTorus L)).map (fun a _ => a)

instance compactFullDiagonal4_finite (n : ℕ) (L : ℝ) [Fact (0 < L)] :
    IsFiniteMeasure (compactFullDiagonal4 n L) :=
  inferInstanceAs (IsFiniteMeasure ((volume : Measure (PAMTorus L)).map (fun a (_ : Fin n) => a)))

theorem compactEndpointMeasureSmoothing4_fullDiagonal {n : ℕ} (L t : ℝ) [Fact (0 < L)]
    (x : Fin (n + 1) → PAMTorus L) :
    compactEndpointMeasureSmoothing4 L t (compactFullDiagonal4 (n + 1) L) (fun _ => 1) x =
      (compactDiagonalProfile4 L t (fun j : Fin n => x j.succ - x 0) : ℂ) := by
  have hMap : Measurable (fun a (_ : Fin (n + 1)) => a : PAMTorus L → Fin (n + 1) → PAMTorus L) :=
    measurable_pi_lambda _ fun _ => measurable_id
  have hp := compactTorusHeat4_measurable L t
  have hM : Measurable (fun q : Fin (n + 1) → PAMTorus L =>
      ∏ j, (compactTorusHeat4 L t (x j - q j) : ℂ)) :=
    Finset.measurable_prod _ fun j _ => Complex.continuous_ofReal.measurable.comp <|
      hp.comp (measurable_const.sub (measurable_pi_apply j))
  simp only [compactEndpointMeasureSmoothing4, mul_one, compactFullDiagonal4]
  rw [integral_map hMap.aemeasurable hM.aestronglyMeasurable]
  change (∫ a : PAMTorus L, ∏ j, (compactTorusHeat4 L t (x j - a) : ℂ)) = _
  rw [← integral_add_right_eq_self (fun a : PAMTorus L => ∏ j, (compactTorusHeat4 L t (x j - a) : ℂ)) (x 0)]
  simp only [compactDiagonalProfile4, ← integral_complex_ofReal, Complex.ofReal_prod, Complex.ofReal_mul,
    Fin.prod_univ_succ]
  apply integral_congr_ae
  exact .of_forall fun a => by
    change (↑(compactTorusHeat4 L t (x 0 - (a + x 0))) *
      ∏ j : Fin n, (compactTorusHeat4 L t (x j.succ - (a + x 0)) : ℂ)) = _
    have h₀ : x 0 - (a + x 0) = -a := by abel
    have h₁ (j : Fin n) : x j.succ - (a + x 0) = x j.succ - x 0 - a := by abel
    simp only [h₀, h₁, compactTorusHeat4_even]

theorem compactDiagonalProfile4_bounded {n : ℕ} (L : ℝ) [hL : Fact (0 < L)] {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, ∀ z : Fin n → PAMTorus L, ‖(compactDiagonalProfile4 L t z : ℂ)‖ ≤ B := by
  obtain ⟨C, hC, hKernel⟩ := periodHeat4Real_uniform
  let D := C * (t⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hp (x : PAMTorus L) : 0 ≤ compactTorusHeat4 L t x := periodHeat4Real_nonneg _ _ _
  have hB (x : PAMTorus L) : compactTorusHeat4 L t x ≤ D := hKernel hL.out ht _
  refine ⟨D ^ n, fun z => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (compactDiagonalProfile4_nonneg L t z)]
  let g (y : PAMTorus L) := compactTorusHeat4 L t y * ∏ j, compactTorusHeat4 L t (z j - y)
  have hprod (y : PAMTorus L) : (∏ j, compactTorusHeat4 L t (z j - y)) ≤ D ^ n := by
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
      (fun j _ => hp (z j - y)) (fun j _ => hB (z j - y))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hgz (y : PAMTorus L) : 0 ≤ g y :=
    mul_nonneg (hp y) (Finset.prod_nonneg fun j _ => hp (z j - y))
  have hg : Measurable g := (compactTorusHeat4_measurable L t).mul <|
    Finset.measurable_prod _ fun j _ => (compactTorusHeat4_measurable L t).comp (measurable_const.sub measurable_id)
  have hI : Integrable g := memLp_one_iff_integrable.mp <| MemLp.of_bound hg.aestronglyMeasurable
    (D * D ^ n) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (hgz y)]
      exact mul_le_mul (hB y) (hprod y) (Finset.prod_nonneg fun j _ => hp _) hD)
  change (∫ y, g y) ≤ _
  calc
    _ ≤ ∫ y, compactTorusHeat4 L t y * D ^ n :=
      integral_mono hI (by
        refine memLp_one_iff_integrable.mp (MemLp.of_bound
          ((compactTorusHeat4_measurable L t).mul_const _).aestronglyMeasurable (D * D ^ n) ?_)
        exact .of_forall fun y => by
          change ‖compactTorusHeat4 L t y * D ^ n‖ ≤ _
          rw [Real.norm_of_nonneg (mul_nonneg (hp y) (pow_nonneg hD _))]
          exact mul_le_mul_of_nonneg_right (hB y) (pow_nonneg hD _))
        (fun y => mul_le_mul_of_nonneg_left (hprod y) (hp y))
    _ = _ := by rw [integral_mul_const, compactTorusHeat4_mass L ht, one_mul]

/-- The unit-mass relative profiles form the exact heat convolution
    semigroup. This is the transport identity for the local diagonal. -/
theorem compactDiagonalProfile4_semigroup {n : ℕ} (L : ℝ) [Fact (0 < L)] {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : Fin n → PAMTorus L) :
    (∫ z, (compactDiagonalProfile4 L s (x - z) : ℂ) * (compactDiagonalProfile4 L t z : ℂ)) =
      (compactDiagonalProfile4 L (s + t) x : ℂ) := by
  obtain ⟨B, hB⟩ := compactDiagonalProfile4_bounded (n := n) L ht
  have hMeas : Measurable (fun z : Fin n → PAMTorus L => (compactDiagonalProfile4 L t z : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (compactDiagonalProfile4_measurable L t)
  have h := compactEndpointSmoothing4_measure_semigroup L (compactFullDiagonal4 (n + 1) L)
    hs ht (fun _ => 1) measurable_const (fun _ => le_rfl) (Fin.cons 0 x)
  have hfull : compactEndpointMeasureSmoothing4 L t (compactFullDiagonal4 (n + 1) L) (fun _ => 1) =
      fun z => (compactDiagonalProfile4 L t (fun j : Fin n => z j.succ - z 0) : ℂ) :=
    funext (compactEndpointMeasureSmoothing4_fullDiagonal L t)
  rw [hfull, compactEndpointMeasureSmoothing4_fullDiagonal] at h
  simp only [Fin.cons_zero, Fin.cons_succ, sub_zero] at h
  exact (compactEndpointSmoothing4_relative_profile L hs (fun z => (compactDiagonalProfile4 L t z : ℂ))
    hMeas hB x).symm.trans h

def compactRelativeSmoothing4 {n : ℕ} (L t : ℝ) [Fact (0 < L)]
    (f : (Fin n → PAMTorus L) → ℂ) (x : Fin n → PAMTorus L) : ℂ :=
  ∫ z, (compactDiagonalProfile4 L t (x - z) : ℂ) * f z

theorem compactRelativeSmoothing4_integral {n : ℕ} (L : ℝ) [Fact (0 < L)] {t B : ℝ}
    (ht : 0 < t) (f : (Fin n → PAMTorus L) → ℂ) (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, compactRelativeSmoothing4 L t f x) = ∫ x, f x := by
  let Z := Fin n → PAMTorus L
  let q (x : Z) : ℂ := compactDiagonalProfile4 L t x
  have hq : Measurable q := Complex.continuous_ofReal.measurable.comp (compactDiagonalProfile4_measurable L t)
  obtain ⟨C, hC⟩ := compactDiagonalProfile4_bounded (n := n) L ht
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let G (p : Z × Z) := q (p.1 - p.2) * f p.2
  have hG : Measurable G := (hq.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)
  have hGI : Integrable G ((volume : Measure Z).prod volume) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hG.aestronglyMeasurable (C * B)
      (.of_forall fun p => by simp only [G, norm_mul]; exact mul_le_mul (hC _) (hB _) (norm_nonneg _) hC₀))
  have hTranslate (z : Z) : (∫ x : Z, q (x - z)) = 1 := by
    have hMP : MeasurePreserving (MeasurableEquiv.addLeft (-z)) :=
      volume_preserving_pi (fun j => measurePreserving_add_left volume (-(z j)))
    have hShift := hMP.integral_comp' q
    change (∫ x, q (-z + x)) = ∫ x, q x at hShift
    have h := (compactDiagonalProfile4_integrable_mass (n := n) L ht).2
    calc
      _ = ∫ x : Z, q (-z + x) := by simp only [sub_eq_add_neg, add_comm]
      _ = _ := hShift.trans (by
        simp only [q, integral_complex_ofReal]
        simpa only [Complex.ofReal_one] using congrArg Complex.ofReal h)
  change (∫ x : Z, ∫ z : Z, G (x, z)) = _
  rw [integral_integral_swap hGI]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change (∫ x : Z, q (x - z) * f z) = f z
    rw [integral_mul_const, hTranslate, one_mul]

/-- Heat transport commutes with the anchored mass projection after the
    projection scale is updated to the sum of heat times. -/
theorem compactDiagonalProjection4_transport {n : ℕ} (L : ℝ) [Fact (0 < L)] {s t B : ℝ}
    (hs : 0 < s) (ht : 0 < t) (f : (Fin n → PAMTorus L) → ℂ) (hf : Measurable f)
    (hB : ∀ x, ‖f x‖ ≤ B) :
    compactDiagonalProjection4 L (s + t) (compactRelativeSmoothing4 L s f) =
      compactRelativeSmoothing4 L s (compactDiagonalProjection4 L t f) := by
  funext x
  unfold compactDiagonalProjection4
  rw [compactRelativeSmoothing4_integral L hs f hf hB]
  let c := ∫ a, f a
  change c * (compactDiagonalProfile4 L (s + t) x : ℂ) =
    ∫ z, (compactDiagonalProfile4 L s (x - z) : ℂ) * (c * (compactDiagonalProfile4 L t z : ℂ))
  simp_rw [mul_left_comm (↑(compactDiagonalProfile4 L s _) : ℂ) c, integral_const_mul,
    compactDiagonalProfile4_semigroup L hs ht]

end PAM4D
