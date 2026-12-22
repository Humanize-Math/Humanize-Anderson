import PAM4D.UVVertexCoefficientDilation
import PAM4D.UVAnchoredDilation
import PAM4D.WilsonLogArityCap
import PAM4D.UVEndpointStationarity

/-!
# Exact rescaling from the physical Wilson entry to the unit-scale UV cumulants
-/

open Function MeasureTheory Polynomial Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L ε : ℝ} [Fact (0 < L)] [Fact (0 < L / ε)]
local notation "T" => PAMTorus L
local notation "U" => PAMTorus (L/ε)

theorem wilsonUVArityScaling (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    aritySpatialScale ε k * (ENNReal.ofReal (ε ^ 4) ^ (k * 2 - 1) * ‖(ε : ℂ)⁻¹ ^ (6*k)‖ₑ) = 1 := by
  have h : ε ^ (4 - 2 * (k : ℝ)) * ((ε ^ 4) ^ (k*2-1) * ε⁻¹ ^ (6*k)) = 1 := by
    rw [← Real.rpow_natCast (ε^4) (k*2-1), ← Real.rpow_natCast ε 4,
      ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε⁻¹ (6*k), ← Real.rpow_neg_one,
      ← Real.rpow_mul hε.le, ← Real.rpow_add hε, ← Real.rpow_add hε]
    have hCast : ((k*2-1 : ℕ) : ℝ) = (k:ℝ)*2-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k*2), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hCast, Nat.cast_mul]
    norm_num
    ring_nf
    exact Real.rpow_zero ε
  rw [← ofReal_norm_eq_enorm, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε.le,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ ε ^ 4)]
  unfold aritySpatialScale
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (ε ^ 4) ^ (k*2-1)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _), h, ENNReal.ofReal_one]

set_option maxHeartbeats 850000 in
theorem wilsonLogEndpointDensity_uvDilation (hε : 0 < ε) {ρ γ δ : ℝ} (hερ : ε ≤ ρ) (hδ : 0 < δ)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) {k : ℕ}
    (m : Fin k → ℂ) (G Q : Fin k → ℂ[X]) (M n : Fin k → ℕ) (A : Ω → C(T,ℂ))
    (z : Fin k × Bool → U) :
    wilsonLogEndpointDensity (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A 0
      (torusUVDilation L ε ∘ z) =
    (ε : ℂ)⁻¹ ^ (6*k) *
      uvArityWhiteEndpointCumulant (P := P) hu huRe (fun j ↦ (ε : ℂ)^2 * m j) hδ G
        (fun j ↦ uvDilationBare ε (Q j)) M n (fun ω ↦ uvDilationSample (A ω)) z := by
  have hShort : 0 ≤ wilsonShortEnd ε ρ :=
    Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa using hερ))
  simp only [wilsonLogEndpointDensity, wilsonHeatTime, if_pos hShort, mul_zero, Real.exp_zero, mul_one, wilsonLogRadius]
  unfold wilsonStochasticEndpointPath uvArityWhiteEndpointCumulant
  let c : ℂ := (ε : ℂ)⁻¹ ^ 6
  let X (i : Fin k) (ω : Ω) := uvAritySmoothedCoefficient4 hδ hu huRe ((ε : ℂ)^2 * m i)
    (G i) (uvDilationBare ε (Q i)) (M i) (n i) (uvDilationSample (A ω)) (uvArityRightHeatProfile4 hδ (z (i,true))) (z (i,false))
  have hSample : (fun i ↦ wilsonSampleEndpointPath hu huRe m G Q M n
      (τ := δ * ε^2) (mul_pos hδ (sq_pos_of_pos hε)) A i (ε^2, torusUVDilation L ε ∘ z)) =
      fun i ω ↦ c * X i ω := by
    funext i ω
    unfold wilsonSampleEndpointPath
    have h := wilsonSmoothedVertexEndpoint_uvDilation hε hu huRe (m i) (s := 1) zero_le_one hδ (A ω)
      (G i) (Q i) (M i) (n i) (z (i,false)) (z (i,true))
    simp only [mul_one, mul_comm (ε ^ 2) δ] at h
    simpa only [X,c,wilsonSmoothedVertexEndpoint_eq_arity, wilsonAritySmoothedCoefficient4, uvAritySmoothedCoefficient4] using h
  rw [hSample, uvOrderedCumulant_mul_slots]
  simp only [c, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rfl

theorem wilsonLogEndpointDensity_entry_norm_eq (hε : 0 < ε) {ρ γ δ : ℝ} (hερ : ε ≤ ρ) (hδ : 0 < δ)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) {k : ℕ} (hk : 0 < k) (p : ℕ)
    (m : Fin k → ℂ) (G Q : Fin k → ℂ[X]) (M n : Fin k → ℕ) (A : Ω → C(T,ℂ))
    (hF : Measurable (wilsonLogEndpointDensity (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A 0))
    (hU : Measurable (uvArityWhiteEndpointCumulant (L := L/ε) (P := P) hu huRe (fun j ↦ (ε : ℂ)^2 * m j) hδ G
      (fun j ↦ uvDilationBare ε (Q j)) M n (fun ω ↦ uvDilationSample (L := L) (ε := ε) (A ω)))) :
    aritySpatialScale ε k * endpointAnchoredNorm ε p
      (wilsonLogEndpointDensity (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A 0) =
      endpointAnchoredNorm 1 p (uvArityWhiteEndpointCumulant (L := L/ε) (P := P) hu huRe (fun j ↦ (ε : ℂ)^2 * m j) hδ G
        (fun j ↦ uvDilationBare ε (Q j)) M n (fun ω ↦ uvDilationSample (L := L) (ε := ε) (A ω))) := by
  have h := endpointAnchoredNorm_uvDilation hε p hF hU (fun x ↦
    wilsonLogEndpointDensity_uvDilation hε hερ hδ hu huRe m G Q M n A x)
  rw [h,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,← mul_assoc,wilsonUVArityScaling hε hk,one_mul]

end PAM4D
