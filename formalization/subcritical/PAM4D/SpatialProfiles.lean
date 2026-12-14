import PAM4D.Torus
import Mathlib.MeasureTheory.Integral.Pi

open Filter MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

/-- Translation invariance converts the total Haar integral to an anchored
    integral with the actual factor `L^4`. -/
theorem stationaryKernel_anchored_mass {n : ℕ} (L : ℝ) [Fact (0 < L)]
    (F : (Fin (n + 1) → PAMTorus L) → ℂ) (hF : Integrable F)
    (hStationary : ∀ a z, F (fun j => a + z j) = F z) :
    (∫ z, F z) = (L ^ 4 : ℝ) • ∫ z : Fin n → PAMTorus L, F (Fin.cons 0 z) := by
  let e : (Fin (n + 1) → PAMTorus L) ≃ᵐ (PAMTorus L × (Fin n → PAMTorus L)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => PAMTorus L) 0
  have he : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => PAMTorus L) 0).symm
  have heq (q : PAMTorus L × (Fin n → PAMTorus L)) : e.symm q = Fin.cons q.1 q.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
  have hFI : Integrable (fun q : PAMTorus L × (Fin n → PAMTorus L) => F (Fin.cons q.1 q.2)) := by
    have h := (he.integrable_comp_emb e.symm.measurableEmbedding).2 hF
    change Integrable (fun q => F (e.symm q)) at h
    simpa only [heq] using h
  have hAnchor (a : PAMTorus L) :
      (∫ z : Fin n → PAMTorus L, F (Fin.cons a z)) = ∫ z : Fin n → PAMTorus L, F (Fin.cons 0 z) := by
    let c : Fin n → PAMTorus L := fun _ => a
    let eC := MeasurableEquiv.addLeft c
    have hC : MeasurePreserving eC := by
      exact volume_preserving_pi (fun j => measurePreserving_add_left volume (c j))
    have hShiftIntegral := hC.integral_comp' (fun z : Fin n → PAMTorus L => F (Fin.cons a z))
    change (∫ z, F (Fin.cons a (c + z))) = (∫ z, F (Fin.cons a z)) at hShiftIntegral
    rw [← hShiftIntegral]
    apply integral_congr_ae
    exact .of_forall fun z => by
      have hShift : Fin.cons a (c + z) = fun j => a + (Fin.cons (α := fun _ => PAMTorus L) 0 z) j := by
        funext j
        refine Fin.cases ?_ (fun _ => ?_) j <;> simp [c]
      change F (Fin.cons a (c + z)) = F (Fin.cons 0 z)
      rw [hShift, hStationary]
  calc
    _ = ∫ q : PAMTorus L × (Fin n → PAMTorus L), F (e.symm q) := (he.integral_comp' F).symm
    _ = ∫ a : PAMTorus L, ∫ z : Fin n → PAMTorus L, F (Fin.cons a z) := by
      simp_rw [heq]
      exact integral_prod _ hFI
    _ = _ := by
      simp_rw [hAnchor]
      rw [integral_const, Measure.real, torusVolume4, ENNReal.toReal_ofReal (by positivity)]

/-- Heat smoothing of the full unit diagonal, as a density on coordinates
    relative to the anchor. There are `n + 1` original endpoints. -/
def compactDiagonalProfile4 {n : ℕ} (L t : ℝ) [Fact (0 < L)] (z : Fin n → PAMTorus L) : ℝ :=
  ∫ y, compactTorusHeat4 L t y * ∏ j, compactTorusHeat4 L t (z j - y)

private theorem compactDiagonalIntegrand_measurable {n : ℕ} (L t : ℝ) [Fact (0 < L)] :
    Measurable (fun q : PAMTorus L × (Fin n → PAMTorus L) =>
      compactTorusHeat4 L t q.1 * ∏ j, compactTorusHeat4 L t (q.2 j - q.1)) := by
  have hp := compactTorusHeat4_measurable L t
  exact (hp.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ =>
    hp.comp (((measurable_pi_apply j).comp measurable_snd).sub measurable_fst))

theorem compactDiagonalProfile4_measurable {n : ℕ} (L t : ℝ) [Fact (0 < L)] :
    Measurable (compactDiagonalProfile4 (n := n) L t) :=
  ((compactDiagonalIntegrand_measurable (n := n) L t).stronglyMeasurable.integral_prod_left'
    (μ := (volume : Measure (PAMTorus L)))).measurable

theorem compactDiagonalProfile4_nonneg {n : ℕ} (L t : ℝ) [Fact (0 < L)] (z : Fin n → PAMTorus L) :
    0 ≤ compactDiagonalProfile4 L t z :=
  integral_nonneg fun y => mul_nonneg (periodHeat4Real_nonneg L t (torusRepresentative4 L y))
    (Finset.prod_nonneg fun j _ => periodHeat4Real_nonneg L t (torusRepresentative4 L (z j - y)))

theorem compactDiagonalProfile4_integrable_mass {n : ℕ} (L : ℝ) [hL : Fact (0 < L)]
    {t : ℝ} (ht : 0 < t) :
    Integrable (compactDiagonalProfile4 (n := n) L t) ∧
      (∫ z, compactDiagonalProfile4 (n := n) L t z) = 1 := by
  obtain ⟨C, hC, hbound⟩ := periodHeat4Real_uniform
  let M := C * (t⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hp (x : PAMTorus L) : compactTorusHeat4 L t x ≤ M := by
    exact hbound hL.out ht _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let G (q : PAMTorus L × (Fin n → PAMTorus L)) :=
    compactTorusHeat4 L t q.1 * ∏ j, compactTorusHeat4 L t (q.2 j - q.1)
  have hG : Measurable G := compactDiagonalIntegrand_measurable L t
  have hGI : Integrable G ((volume : Measure (PAMTorus L)).prod volume) := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hG.aestronglyMeasurable (M * M ^ n) ?_)
    exact .of_forall fun q => by
      have hnon (x : PAMTorus L) : 0 ≤ compactTorusHeat4 L t x := periodHeat4Real_nonneg _ _ _
      change ‖compactTorusHeat4 L t q.1 * ∏ j, compactTorusHeat4 L t (q.2 j - q.1)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (hnon _) (Finset.prod_nonneg fun j _ => hnon _))]
      have hprod := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
        (fun j _ => hnon (q.2 j - q.1)) (fun j _ => hp (q.2 j - q.1))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
      exact mul_le_mul (hp _) hprod (Finset.prod_nonneg fun j _ => hnon _) hM
  refine ⟨hGI.swap.integral_prod_left, ?_⟩
  change (∫ z, ∫ y, G (y, z)) = 1
  rw [← integral_prod_symm G hGI, integral_prod G hGI]
  have hInner (y : PAMTorus L) :
      (∫ z : Fin n → PAMTorus L, G (y, z)) = compactTorusHeat4 L t y := by
    simp only [G, integral_const_mul]
    have hShift : (∫ z : PAMTorus L, compactTorusHeat4 L t (z - y)) = 1 := by
      simp only [sub_eq_add_neg]
      exact (integral_add_right_eq_self (compactTorusHeat4 L t) (-y)).trans (compactTorusHeat4_mass L ht)
    have hProd : (∫ z : Fin n → PAMTorus L, ∏ j, compactTorusHeat4 L t (z j - y)) = 1 :=
      (integral_fintype_prod_eq_prod (Fin n)
        (fun (_ : Fin n) (z : PAMTorus L) => compactTorusHeat4 L t (z - y))).trans
        (by simp only [hShift, Finset.prod_const_one])
    rw [hProd, mul_one]
  simp_rw [hInner]
  exact compactTorusHeat4_mass L ht

/-- Projection onto the smoothed local diagonal by anchored mass. -/
def compactDiagonalProjection4 {n : ℕ} (L t : ℝ) [Fact (0 < L)]
    (f : (Fin n → PAMTorus L) → ℂ) (z : Fin n → PAMTorus L) : ℂ :=
  (∫ x, f x) * (compactDiagonalProfile4 L t z : ℂ)

theorem compactDiagonalProjection4_integral {n : ℕ} (L : ℝ) [Fact (0 < L)]
    {t : ℝ} (ht : 0 < t) (f : (Fin n → PAMTorus L) → ℂ) :
    (∫ z, compactDiagonalProjection4 L t f z) = ∫ z, f z := by
  simp only [compactDiagonalProjection4, integral_const_mul, integral_complex_ofReal,
    (compactDiagonalProfile4_integrable_mass (n := n) L ht).2, Complex.ofReal_one, mul_one]

theorem compactDiagonalProjection4_idempotent {n : ℕ} (L : ℝ) [Fact (0 < L)]
    {t : ℝ} (ht : 0 < t) (f : (Fin n → PAMTorus L) → ℂ) :
    compactDiagonalProjection4 L t (compactDiagonalProjection4 L t f) = compactDiagonalProjection4 L t f := by
  funext z
  unfold compactDiagonalProjection4
  rw [show (∫ x, (∫ x, f x) * (compactDiagonalProfile4 L t x : ℂ)) = ∫ x, f x from
    compactDiagonalProjection4_integral L ht f]

theorem compactDiagonalProjection4_complement_mass_zero {n : ℕ} (L : ℝ) [Fact (0 < L)]
    {t : ℝ} (ht : 0 < t) {f : (Fin n → PAMTorus L) → ℂ} (hf : Integrable f) :
    (∫ z, f z - compactDiagonalProjection4 L t f z) = 0 := by
  have h : Integrable (compactDiagonalProjection4 L t f) :=
    (compactDiagonalProfile4_integrable_mass (n := n) L ht).1.ofReal.const_mul _
  rw [integral_sub hf h, compactDiagonalProjection4_integral L ht, sub_self]

theorem compactTorusHeat4_even (L : ℝ) [Fact (0 < L)] (t : ℝ) (x : PAMTorus L) :
    compactTorusHeat4 L t (-x) = compactTorusHeat4 L t x := by
  obtain ⟨u, rfl⟩ : ∃ u, torusProjection4 L u = x := ⟨_, torusProjection4_representative L x⟩
  rw [← show torusProjection4 L (-u) = -torusProjection4 L u from rfl,
    compactTorusHeat4_projection, compactTorusHeat4_projection, periodHeat4Real, periodHeat4Real,
    periodHeat4_neg]

/-- A stationary singleton smoothed at both endpoints depends only on the
    sum of the two heat times. This permits moving the unflagged heat factor
    to the other endpoint in the tagged covariance hierarchy. -/
theorem stationarySingleton_heat_smoothing (L : ℝ) [hL : Fact (0 < L)] {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (f : PAMTorus L → ℂ) (hf : Measurable f)
    {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) (x y : PAMTorus L) :
    (∫ a : PAMTorus L, ∫ b : PAMTorus L,
      (compactTorusHeat4 L s (x - a) : ℂ) * (compactTorusHeat4 L t (y - b) : ℂ) * f (a - b)) =
    ∫ a : PAMTorus L, (compactTorusHeat4 L (s + t) (x - a) : ℂ) * f (a - y) := by
  let ps (a : PAMTorus L) : ℂ := compactTorusHeat4 L s a
  let pt (a : PAMTorus L) : ℂ := compactTorusHeat4 L t a
  let pst (a : PAMTorus L) : ℂ := compactTorusHeat4 L (s + t) a
  let G (q : PAMTorus L × PAMTorus L) := ps (x - q.1) * pt (y - q.2) * f (q.1 - q.2)
  let H (q : PAMTorus L × PAMTorus L) := ps (x - (q.1 + q.2)) * pt (y - q.2) * f q.1
  have hps : Measurable ps := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L s)
  have hpt : Measurable pt := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L t)
  obtain ⟨C, hC, hBound⟩ := periodHeat4Real_uniform
  let M (r : ℝ) := C * (r⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hM (r : ℝ) : 0 ≤ M r := by dsimp [M]; positivity
  have hp (r : ℝ) (hr : 0 < r) (u : PAMTorus L) : ‖(compactTorusHeat4 L r u : ℂ)‖ ≤ M r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 L r u from
      periodHeat4Real_nonneg L r (torusRepresentative4 L u))]
    exact hBound hL.out hr _
  have hGI : Integrable G ((volume : Measure (PAMTorus L)).prod volume) := by
    have hG : Measurable G := ((hps.comp (measurable_const.sub measurable_fst)).mul
      (hpt.comp (measurable_const.sub measurable_snd))).mul (hf.comp (measurable_fst.sub measurable_snd))
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hG.aestronglyMeasurable (M s * M t * B) ?_)
    exact .of_forall fun q => by
      simp only [G, norm_mul]
      exact mul_le_mul (mul_le_mul (hp s hs _) (hp t ht _) (norm_nonneg _) (hM s)) (hB _)
        (norm_nonneg _) (mul_nonneg (hM s) (hM t))
  have hHI : Integrable H ((volume : Measure (PAMTorus L)).prod volume) := by
    have hH : Measurable H := ((hps.comp (measurable_const.sub (measurable_fst.add measurable_snd))).mul
      (hpt.comp (measurable_const.sub measurable_snd))).mul (hf.comp measurable_fst)
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hH.aestronglyMeasurable (M s * M t * B) ?_)
    exact .of_forall fun q => by
      simp only [H, norm_mul]
      exact mul_le_mul (mul_le_mul (hp s hs _) (hp t ht _) (norm_nonneg _) (hM s)) (hB _)
        (norm_nonneg _) (mul_nonneg (hM s) (hM t))
  have hcompose (d : PAMTorus L) :
      (∫ b : PAMTorus L, ps (x - (d + b)) * pt (y - b)) = pst (x - y - d) := by
    rw [← integral_add_right_eq_self (fun b => ps (x - (d + b)) * pt (y - b)) y]
    have htrans (b : PAMTorus L) : ps (x - (d + (b + y))) * pt (y - (b + y)) =
        ps (x - y - d - b) * pt b := by
      rw [show x - (d + (b + y)) = x - y - d - b by abel,
        show y - (b + y) = -b by abel]
      simp only [pt, compactTorusHeat4_even]
    simp_rw [htrans, ps, pt, pst, ← Complex.ofReal_mul, integral_complex_ofReal]
    simpa only [sub_zero] using congrArg Complex.ofReal (compactTorusHeat4_semigroup L hs ht (x - y - d) 0)
  calc
    _ = ∫ b : PAMTorus L, ∫ a : PAMTorus L, G (a, b) := integral_integral_swap hGI
    _ = ∫ b : PAMTorus L, ∫ d : PAMTorus L, H (d, b) := by
      apply integral_congr_ae
      exact .of_forall fun b => by
        change (∫ a : PAMTorus L, G (a, b)) = ∫ d : PAMTorus L, H (d, b)
        rw [← integral_add_right_eq_self (fun a => G (a, b)) b]
        simp only [G, H, add_sub_cancel_right]
    _ = ∫ d : PAMTorus L, ∫ b : PAMTorus L, H (d, b) := (integral_integral_swap hHI).symm
    _ = ∫ d : PAMTorus L, pst (x - y - d) * f d := by
      apply integral_congr_ae
      exact .of_forall fun d => by
        simp only [H, integral_mul_const, hcompose]
    _ = _ := by
      rw [← integral_add_right_eq_self (fun a => pst (x - a) * f (a - y)) y]
      apply integral_congr_ae
      exact .of_forall fun d => by
        change pst (x - y - d) * f d = pst (x - (d + y)) * f (d + y - y)
        rw [add_sub_cancel_right, show x - y - d = x - (d + y) by abel]

end PAM4D
