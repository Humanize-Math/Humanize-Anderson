import Critical.RealAxis
import Critical.Fourier
import FixedMass.ScaleResolvent

/-!
# Exterior heat factors in the real-axis comparison

Use the H⁻⁵ estimate of PAM4D to control the remaining coefficients after
spending two derivatives on the heat multiplier. The estimate works for an
anisotropic symbol bounded above by a constant times the Fourier energy.
-/

noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass
open scoped ENNReal InnerProductSpace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev K5 (R : Op) := torusOperatorKernelH5 (L := 1) le_rfl R

private theorem factor_bound (k : Mode) : factor 11 k * energy k ≤ 1 := by
  have hp := zero_lt_one.trans_le (energy_ge k)
  have he : factor 2 k = (energy k)⁻¹ := by
    rw [factor, Real.rpow_neg hp.le, Real.rpow_two, ← inv_pow, Real.sqrt_sq (by positivity)]
  rw [show (11 : ℝ) = 9+2 by norm_num, factor_add, he, mul_assoc, inv_mul_cancel₀ hp.ne',
    mul_one]
  exact factor_le (by norm_num) _

private theorem norm_mono {x y : Fourier} (h : ∀ k, ‖x k‖ ≤ ‖y k‖) : ‖x‖ ≤ ‖y‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  apply lp.norm_le_of_tsum_le hp (norm_nonneg _)
  rw [lp.norm_rpow_eq_tsum hp y]
  exact ((lp.memℓp x).summable hp).tsum_le_tsum
    (fun k => Real.rpow_le_rpow (norm_nonneg _) (h k) hp.le)
    ((lp.memℓp y).summable hp)

private theorem lower_sub (R S : Op) :
    kernel16 R - kernel16 S = kernel16 (R-S) := by
  have he : K5 (R-S) = K5 R - K5 S := map_sub (torusOperatorKernelH5Linear le_rfl) _ _
  ext k
  change _ = (factor 11 k : ℂ) * K5 (R-S) k
  rw [he]
  simp only [lp.coeFn_sub,Pi.sub_apply,kernel16,lower_apply,mul_sub]

/-- A common projection constant for the unrestricted operator difference
and the two exterior heat factors. -/
theorem kernel16_bounds :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ R S : Op, dist (kernel16 R) (kernel16 S) ≤ C * ‖R-S‖) ∧
      ∀ (P : Op) (b : Mode → ℝ) (s : ℝ), 0 ≤ s →
        (∀ k, 0 ≤ b k ∧ b k ≤ s * energy k) →
        (∀ (R : Op) (k : Mode), torusOperatorKernelCoeff (P * R * P) k.1 k.2 =
          (Real.exp (-b k) : ℂ) * torusOperatorKernelCoeff R k.1 k.2) →
        ∀ R : Op, dist (kernel16 R) (kernel16 (P * R * P)) ≤ C * s * ‖R‖ := by
  obtain ⟨C,hC,h⟩ := torusOperatorKernelH5_norm_le
  have hn (R : Op) : ‖K5 R‖ ≤ C * ‖R‖ := by simpa using h 1 le_rfl R
  refine ⟨C,hC,?_,?_⟩
  · intro R S
    rw [dist_eq_norm,lower_sub]
    exact (lower_bound _ _).trans (hn _)
  intro P b s hs hb hcoeff R
  have hK (k : Mode) : K5 (P * R * P) k = (Real.exp (-b k) : ℂ) * K5 R k := by
    unfold K5
    rw [torusOperatorKernelH5_apply,torusOperatorKernelH5_apply, torusOperatorH5Coord,
      torusOperatorH5Coord,hcoeff]
    ring
  have hpt (k : Mode) : factor 11 k * (1 - Real.exp (-b k)) ≤ s := by
    have hu : 1 - Real.exp (-b k) ≤ s * energy k := by
      linarith only [Real.add_one_le_exp (-b k),(hb k).2]
    have hv := mul_le_mul_of_nonneg_left hu (factor_pos 11 k).le
    linarith only [hv, mul_le_mul_of_nonneg_left (factor_bound k) hs]
  have hdiff : ‖kernel16 R - kernel16 (P * R * P)‖ ≤ ‖(s : ℂ) • K5 R‖ := by
    apply norm_mono
    intro k
    change ‖(factor 11 k : ℂ) * K5 R k - (factor 11 k : ℂ) * K5 (P*R*P) k‖ ≤
      ‖(s : ℂ) * K5 R k‖
    have he : 0 ≤ 1 - Real.exp (-b k) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hb k).1))
    rw [hK, show (factor 11 k : ℂ) * K5 R k -
        (factor 11 k : ℂ) * ((Real.exp (-b k) : ℂ) * K5 R k) =
        ((factor 11 k * (1 - Real.exp (-b k)) : ℝ) : ℂ) * K5 R k by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs,
      Real.norm_of_nonneg (mul_nonneg (factor_pos _ _).le he)]
    exact mul_le_mul_of_nonneg_right (hpt k) (norm_nonneg _)
  rw [dist_eq_norm]
  refine (hdiff.trans (norm_smul_le _ _)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg hs,mul_comm C s,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn R) hs

private theorem heat_mode {r : ℝ} (hr : 0 < r) (k : Grid 4) :
    massiveHeat 1 r hr (torusOperatorMode 1 k) =
      (freeHeatSymbol r (massiveFrequency 1 k) : ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [massiveHeat_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : l = k
  · rw [h]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero h,mul_zero,mul_zero]

/-- On the unit torus the square root of the massive heat multiplier
satisfies the outer-factor estimate in `Regular.exterior`. -/
theorem exterior_massive :
    ∃ C : ℝ, 0 ≤ C ∧
    (∀ R S : Op, dist (kernel16 R) (kernel16 S) ≤ C * ‖R-S‖) ∧
    ∀ (s : ℝ) (hs : 0 < s) (R : Op),
      let P := massiveHeat 1 (s/2) (half_pos hs)
      dist (kernel16 R) (kernel16 (P * R * P)) ≤ C * s * ‖R‖ := by
  obtain ⟨C,hC,hF,h⟩ := kernel16_bounds
  refine ⟨C,hC,hF,?_⟩
  intro s hs R
  let P := massiveHeat 1 (s/2) (half_pos hs)
  let b := fun k : Mode => s/2 * (massiveFrequency 1 k.1 + massiveFrequency 1 k.2)
  apply h P b s hs.le
  · intro k
    have he : massiveFrequency 1 k.1 + massiveFrequency 1 k.2 = energy k + 1 := by
      change 1 + frequency k.1 + (1 + frequency k.2) = 1 + frequency k.1 + frequency k.2 + 1
      ring
    unfold b
    rw [he]
    constructor <;> nlinarith only [energy_ge k, hs, mul_le_mul_of_nonneg_left (energy_ge k) hs.le]
  · intro S k
    have he := massiveHeat_repr (m := 1) (half_pos hs) (S (torusOperatorMode 1 k.2)) k.1
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
      torusOperatorFourierBasis_apply] at he
    change ⟪torusOperatorMode 1 k.1,P (S (P (torusOperatorMode 1 k.2)))⟫_ℂ = _
    unfold P
    rw [heat_mode, map_smul, map_smul, inner_smul_right, he, torusOperatorKernelCoeff]
    rw [← mul_assoc, ← Complex.ofReal_mul, freeHeatSymbol, freeHeatSymbol, ← Real.exp_add]
    unfold b
    congr 3
    ring


/-- The inverse heat identity (inverseheat) on the common Fourier domain.
D is K⁻¹, Q is the exterior heat factor, and F = K⁻¹Q = QK⁻¹.
R is the screened inverse, with screening L = FQ. The equations for F
are bounded multiplier identities. The domain of the proposed inverse
is obtained by factoring it through K. -/
theorem inverse_heat {B B' D H : Hamiltonian} {K Q F L R U : Op}
    (hK : IsDomainInverse D K) (hR : IsDomainInverse B' R) (hU : IsDomainInverse B U)
    (hB : ∀ u, B' u = B u + L (u : UnitTorusL2))
    (hH : ∀ u, H u = D u - F (R (F (u : UnitTorusL2))))
    (hkf : ∀ x, K (F x) = Q x) (hfk : ∀ x, F (K x) = Q x)
    (hfq : ∀ x, F (Q x) = L x) :
    IsDomainInverse H (K + Q * U * Q) := by
  let S := K + Q * U * Q
  have he (x : UnitTorusL2) : S x = K (x + F (U (Q x))) := by
    rw [map_add, hkf]
    rfl
  have hdom (x : UnitTorusL2) : S x ∈ UnitTorusDomain := by
    rw [he]
    exact hK.inDomain _
  refine ⟨hdom,?_,?_⟩
  · intro x
    have h1 : F (S x) = B' ⟨U (Q x),hU.inDomain _⟩ := by
      change F (K x + Q (U (Q x))) = _
      rw [map_add,hfk,hfq,hB,hU.apply_inverse]
    have h2 : R (F (S x)) = U (Q x) := by
      rw [h1,hR.inverse_apply]
    have h3 : D ⟨S x,hdom x⟩ = x + F (U (Q x)) := by
      have hh := hK.apply_inverse (x + F (U (Q x)))
      exact (congrArg D (Subtype.ext (he x))).trans hh
    change H ⟨S x,hdom x⟩ = x
    rw [hH,h3]
    change x + F (U (Q x)) - F (R (F (S x))) = x
    rw [h2,add_sub_cancel_right]
  · intro u
    let x := H u
    let y := R (F (u : UnitTorusL2))
    have h1 : (u : UnitTorusL2) = K x + Q y := by
      have ht : D u = x + F y := (sub_eq_iff_eq_add.mp (hH u).symm)
      have hh := hK.inverse_apply u
      rw [ht,map_add,hkf] at hh
      exact hh.symm
    have h2 : B ⟨y,hR.inDomain _⟩ = Q x := by
      have hr := hR.apply_inverse (F (u : UnitTorusL2))
      rw [hB] at hr
      change B ⟨y,hR.inDomain _⟩ + L y = F (u : UnitTorusL2) at hr
      have ht := congrArg F h1
      rw [map_add,hfk,hfq] at ht
      exact add_right_cancel (hr.trans ht)
    have h3 := hU.inverse_apply ⟨y,hR.inDomain _⟩
    rw [h2] at h3
    change K x + Q (U (Q x)) = (u : UnitTorusL2)
    rw [h3]
    exact h1.symm


private def bridgeSymbol (s x : ℝ) :=
  freeHeatSymbol (s/2) x / cutoffGreenSymbol s x

private theorem bridgeSymbol_bound {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    ‖(bridgeSymbol s x : ℂ)‖ ≤ (s/2)⁻¹ := by
  have hp := cutoffGreenSymbol_pos hs hx
  have hq := cutoffGreenSymbol_pos (half_pos hs) hx
  have hle : cutoffGreenSymbol (s/2) x ≤ cutoffGreenSymbol s x := by
    unfold cutoffGreenSymbol
    apply div_le_div_of_nonneg_right _ hx.le
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  unfold bridgeSymbol
  rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (freeHeatSymbol_pos _ _).le hp.le)]
  calc
    _ ≤ freeHeatSymbol (s/2) x / cutoffGreenSymbol (s/2) x :=
      div_le_div_of_nonneg_left (freeHeatSymbol_pos _ _).le hq hle
    _ = correctionSymbol (s/2) x := by
      rw [div_eq_iff hq.ne',mul_comm,cutoffGreenSymbol_mul_correctionSymbol (half_pos hs) hx]
    _ ≤ _ := correctionSymbol_le_inv_time (half_pos hs) hx

private theorem bridgeSymbol_mul {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    bridgeSymbol s x * freeHeatSymbol (s/2) x = correctionSymbol s x := by
  apply mul_left_cancel₀ (cutoffGreenSymbol_pos hs hx).ne'
  rw [← mul_assoc, bridgeSymbol, mul_div_cancel₀ _ (cutoffGreenSymbol_pos hs hx).ne',
    cutoffGreenSymbol_mul_correctionSymbol hs hx]
  unfold freeHeatSymbol
  rw [← Real.exp_add]
  congr 1
  ring

/-- Bounded extension of the potentially unbounded product K⁻¹Q. -/
def heatBridge (m s : ℝ) (hm : 0 < m) (hs : 0 < s) : Op :=
  torusFourierMultiplier (fun k => (bridgeSymbol s (massiveFrequency m k) : ℂ))
    (inv_nonneg.mpr (half_pos hs).le) (fun k => bridgeSymbol_bound hs (massiveFrequency_pos hm k))

private theorem heatBridge_repr {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (f : UnitTorusL2)
    (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (heatBridge m s hm hs f) k =
      (bridgeSymbol s (massiveFrequency m k) : ℂ) * (torusOperatorFourierBasis 1).repr f k :=
  torusFourierMultiplier_repr _ _ _ f k

/-- Formula (inverseheat) for the actual scalar free multipliers. -/
theorem inverse_heat_massive {m s : ℝ} (hm : 0 < m) (hs : 0 < s)
    {B B' H : Hamiltonian} {R U : Op} (hR : IsDomainInverse B' R) (hU : IsDomainInverse B U)
    (hB : ∀ u, B' u = B u + freeCorrection m s hm hs (u : UnitTorusL2))
    (hH : ∀ u, H u = regularizedFree m s hm hs u -
      heatBridge m s hm hs (R (heatBridge m s hm hs (u : UnitTorusL2)))) :
    let Q := massiveHeat m (s/2) (half_pos hs)
    IsDomainInverse H (cutoffGreen m s hm hs + Q * U * Q) := by
  apply inverse_heat (cutoffGreen_isDomainInverse hm hs) hR hU hB hH
  · intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [cutoffGreen_repr,heatBridge_repr,massiveHeat_repr,← mul_assoc,← Complex.ofReal_mul,
      bridgeSymbol,mul_div_cancel₀ _ (cutoffGreenSymbol_pos hs (massiveFrequency_pos hm k)).ne']
  · intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [heatBridge_repr,cutoffGreen_repr,massiveHeat_repr,← mul_assoc,← Complex.ofReal_mul,
      bridgeSymbol,div_mul_cancel₀ _ (cutoffGreenSymbol_pos hs (massiveFrequency_pos hm k)).ne']
  · intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [heatBridge_repr,massiveHeat_repr,freeCorrection_repr,← mul_assoc,← Complex.ofReal_mul,
      bridgeSymbol_mul hs (massiveFrequency_pos hm k)]

end Critical.RealAxis
