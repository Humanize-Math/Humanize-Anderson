import PAM4D.WilsonMovingCumulantHeat
import PAM4D.EndpointProfileNorm
import PAM4D.RelativeArityTransport

/-!
# Complete weighted heat transport on the logarithmic scale
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonRelativeLift {n : ℕ} (f : (Fin n → T) → ℂ) (z : Fin (n + 1) → T) : ℂ :=
  f (fun j ↦ z j.succ - z 0)

omit [Fact (0 < L)] in
theorem wilsonRelativeLift_stationary {n : ℕ} (f : (Fin n → T) → ℂ) (a : T) (z : Fin (n + 1) → T) :
    wilsonRelativeLift f (fun j ↦ a + z j) = wilsonRelativeLift f z := by
  simp only [wilsonRelativeLift, add_sub_add_left_eq_sub]

omit [Fact (0 < L)] in
theorem wilsonRelativeLift_measurable {n : ℕ} {f : (Fin n → T) → ℂ} (hf : Measurable f) :
    Measurable (wilsonRelativeLift f) :=
  hf.comp (measurable_pi_lambda _ fun j ↦ (measurable_pi_apply j.succ).sub (measurable_pi_apply 0))

omit [Fact (0 < L)] in
theorem wilsonRelativeLift_continuous {n : ℕ} {f : (Fin n → T) → ℂ} (hf : Continuous f) :
    Continuous (wilsonRelativeLift f) :=
  hf.comp (continuous_pi fun j ↦ (continuous_apply j.succ).sub (continuous_apply 0))

omit [Fact (0 < L)] in
theorem wilsonRelativeLift_cons_zero {n : ℕ} (f : (Fin n → T) → ℂ) (z : Fin n → T) :
    wilsonRelativeLift f (Fin.cons 0 z) = f z := by
  simp [wilsonRelativeLift]

omit [Fact (0 < L)] in
private theorem wilsonAnchorAtZero_cons {n : ℕ} (z : Fin n → T) :
    fillEndpoint (0 : Fin (n + 1)) 0 (fun j ↦ z ((finSuccAboveEquiv 0).symm j)) = Fin.cons 0 z := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · have hJ : (finSuccAboveEquiv 0 i : Fin (n + 1)) = i.succ := rfl
    change fillEndpoint (0 : Fin (n + 1)) 0 (fun j ↦ z ((finSuccAboveEquiv 0).symm j))
      (finSuccAboveEquiv 0 i) = Fin.cons (α := fun _ ↦ T) 0 z i.succ
    rw [fillEndpoint_other, Equiv.symm_apply_apply, Fin.cons_succ]

theorem endpointAnchoredNorm_relativeLift {n : ℕ} {r : ℝ} (hr : 0 < r) (P : ℕ)
    {f : (Fin n → T) → ℂ} (hf : Measurable f) (hFC : Continuous f) :
    endpointAnchoredNorm r P (wilsonRelativeLift f) =
      ENNReal.ofReal (uvWeightedL1 volume (uvScaledExteriorWeight r P) f) := by
  rw [endpointAnchoredNorm_eq_uvWeightedL1_of_continuous hr P _ (wilsonRelativeLift_measurable hf)
    (wilsonRelativeLift_continuous hFC) (wilsonRelativeLift_stationary f) 0 (finSuccAboveEquiv 0)]
  have hEq : orderedAnchoredProfile (wilsonRelativeLift f) 0 (finSuccAboveEquiv 0) = f := by
    funext z
    unfold orderedAnchoredProfile
    rw [wilsonAnchorAtZero_cons, wilsonRelativeLift_cons_zero]
  rw [hEq]

theorem wilsonExteriorHeatTransport_measurable {I : Type*} [Fintype I] (t : ℝ)
    {f : (I → T) → ℂ} (hf : Measurable f) : Measurable (wilsonExteriorHeatTransport t f) := by
  have h (j : I) : Measurable (fun z : (I → T) × (I → T) ↦ z.1 j - z.2 j) :=
    ((measurable_pi_apply j).comp measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd)
  have hM : Measurable (fun z : (I → T) × (I → T) ↦ wilsonExteriorHeatKernel t z.1 z.2 * f z.2) :=
    (Finset.measurable_prod _ fun j _ ↦ Complex.continuous_ofReal.measurable.comp
      ((compactTorusHeat4_measurable L t).comp (h j))).mul (hf.comp measurable_snd)
  exact (hM.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem wilsonExteriorHeatTransport_continuous {I : Type*} [Fintype I] {t : ℝ} (ht : 0 < t)
    {f : (I → T) → ℂ} (hf : Continuous f) : Continuous (wilsonExteriorHeatTransport t f) := by
  have h (j : I) : Continuous (fun z : (I → T) × (I → T) ↦ z.1 j - z.2 j) :=
    ((continuous_apply j).comp continuous_fst).sub ((continuous_apply j).comp continuous_snd)
  have hC : Continuous (fun z : (I → T) × (I → T) ↦ wilsonExteriorHeatKernel t z.1 z.2 * f z.2) :=
    (continuous_finset_prod _ fun j _ ↦ Complex.continuous_ofReal.comp
      ((uvCompactTorusHeat4_continuous ht).comp (h j))).mul (hf.comp continuous_snd)
  simpa only [Measure.restrict_univ, wilsonExteriorHeatTransport] using
    (continuous_parametric_integral_of_continuous (μ := (volume : Measure (I → T))) hC isCompact_univ)

theorem wilsonExteriorHeatTransport_relativeLift {n : ℕ} {t : ℝ} (ht : 0 < t)
    {f : (Fin n → T) → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    wilsonExteriorHeatTransport t (wilsonRelativeLift f) =
      wilsonRelativeLift (compactRelativeSmoothing4 L t f) := by
  funext z
  let w (j : Fin n) := z j.succ - z 0
  have hz : z = (fun j ↦ z 0 + Fin.cons (α := fun _ ↦ T) 0 w j) := by
    funext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp
    · dsimp [w]; simp [add_sub_cancel]
  change compactEndpointSmoothing4 L t (wilsonRelativeLift f) z = compactRelativeSmoothing4 L t f w
  conv_lhs => rw [hz]
  rw [compactEndpointSmoothing4_stationary L t _ (wilsonRelativeLift_stationary f)]
  exact compactEndpointSmoothing4_relative_profile L ht f hf hB w

theorem endpointAnchoredNorm_relative_heat_eq {n : ℕ} {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (P : ℕ)
    {f : (Fin n → T) → ℂ} (hf : Measurable f) (hFC : Continuous f) :
    endpointAnchoredNorm R P (wilsonExteriorHeatTransport t (wilsonRelativeLift f)) =
      ENNReal.ofReal (uvWeightedL1 volume (uvScaledExteriorWeight R P) (compactRelativeSmoothing4 L t f)) := by
  let FC : C((Fin n → T), ℂ) := ⟨f, hFC⟩
  have hB (z : Fin n → T) : ‖f z‖ ≤ ‖FC‖ := FC.norm_coe_le_norm z
  have hLift := wilsonExteriorHeatTransport_relativeLift ht hf hB
  have hOutP (z : Fin n → T) :
      compactRelativeSmoothing4 L t f z = wilsonExteriorHeatTransport t (wilsonRelativeLift f) (Fin.cons 0 z) := by
    rw [hLift, wilsonRelativeLift_cons_zero]
  have hConsM : Measurable (Fin.cons (α := fun _ ↦ T) 0 :
      (Fin n → T) → (Fin (n + 1) → T)) := by
    apply measurable_pi_lambda
    intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa only [Fin.cons_zero] using measurable_const
    · simpa only [Fin.cons_succ] using measurable_pi_apply j
  have hConsC : Continuous (Fin.cons (α := fun _ ↦ T) 0 :
      (Fin n → T) → (Fin (n + 1) → T)) := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa only [Fin.cons_zero] using continuous_const
    · simpa only [Fin.cons_succ] using continuous_apply j
  have hOutM : Measurable (compactRelativeSmoothing4 L t f) := by
    rw [funext hOutP]
    exact (wilsonExteriorHeatTransport_measurable t (wilsonRelativeLift_measurable hf)).comp hConsM
  have hOutC : Continuous (compactRelativeSmoothing4 L t f) := by
    rw [funext hOutP]
    exact (wilsonExteriorHeatTransport_continuous ht (wilsonRelativeLift_continuous hFC)).comp hConsC
  rw [hLift, endpointAnchoredNorm_relativeLift hR P hOutM hOutC]

private theorem aritySpatialScale_radiusRatio {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {k : ℕ} (hk : 3 ≤ k) :
    aritySpatialScale R k = aritySpatialScale r k * ENNReal.ofReal ((r / R) ^ (2 * k - 4)) := by
  have hExp : ((2 * k - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 4 := by
    rw [Nat.cast_sub (show 4 ≤ 2 * k by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  unfold aritySpatialScale
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  congr 1
  rw [← Real.rpow_natCast, hExp, Real.div_rpow hr.le hR.le]
  rw [show (4 : ℝ) - 2 * (k : ℝ) = -(2 * (k : ℝ) - 4) by ring, Real.rpow_neg hr.le,
    Real.rpow_neg hR.le, div_eq_mul_inv]
  rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_mul]

/-- The higher-arity heat propagation factor in the complete physical
norm is the checked logarithmic arity kernel. -/
theorem endpointAnchoredNorm_arityHeatTransport (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ} (_hk : 3 ≤ k) {L R v : ℝ} [Fact (0 < L)],
      0 < R → 0 < v → ∀ (f : (Fin (2 * k - 1) → PAMTorus L) → ℂ), Measurable f → Continuous f →
      let r := R * Real.exp (-v)
      let t := δ * (R ^ 2 - r ^ 2)
      aritySpatialScale R k * endpointAnchoredNorm R P (wilsonExteriorHeatTransport t (wilsonRelativeLift f)) ≤
        ENNReal.ofReal (C * arityKernel P k v) * (aritySpatialScale r k * endpointAnchoredNorm r P (wilsonRelativeLift f)) := by
  obtain ⟨C, hC, hBound⟩ := compactRelativeSmoothing4_arityKernel_bound P hδ
  refine ⟨C, hC, ?_⟩
  intro k hk L R v hL hR hv f hf hFC r t
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R :=
    (mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)) hR).trans_eq (mul_one R)
  have ht : 0 < t := mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  let FC : C((Fin (2 * k - 1) → PAMTorus L), ℂ) := ⟨f, hFC⟩
  have hBoundF (z : Fin (2 * k - 1) → PAMTorus L) : ‖f z‖ ≤ ‖FC‖ := FC.norm_coe_le_norm z
  rw [endpointAnchoredNorm_relative_heat_eq hR ht P hf hFC,
    endpointAnchoredNorm_relativeLift hr P hf hFC, aritySpatialScale_radiusRatio hr hR hk, mul_assoc]
  have hFactor : 0 ≤ C * arityKernel P k v := by
    unfold arityKernel
    positivity
  rw [← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hr.le hR.le) _),
    mul_left_comm (ENNReal.ofReal (C * arityKernel P k v)),
    ← ENNReal.ofReal_mul hFactor]
  apply mul_le_mul_left'
  exact ENNReal.ofReal_le_ofReal (hBound hk hR hv f hf hBoundF)

end PAM4D
