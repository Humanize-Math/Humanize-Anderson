import FixedMass.PhysicalInitialQuadraticBound
import FixedMass.PhysicalNonlinearMeshRates
import FixedMass.NonlinearBernsteinScalarRate
import FixedMass.TerminalGoodEvent

/-! The initial quadratic correction at the literal microscopic radius
has the v9 single-increment probability and threshold. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem eventually_measure_physicalInitialQuadraticPairing_rate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c c₀ strength K J : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c)
    (hc₀ : 0 < c₀) (hg : 0 < strength) (hK : 0 ≤ K) (hJ : 0 < J)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ L : ℝ in atTop, ∀ {N k₀ : ℕ} (hN₀ : 0 < N) (hk₀ : 1 ≤ k₀)
      {Binit ε r z C₀ : ℝ} [Fact (0 < (1 : ℝ)/(c*ε))] [Fact (0 < (1 : ℝ)/r)]
      (hBinit : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r), ε < 1 → logCutoff ε = L →
      ε*(2*(φ.radius+3)) < 1 → Binit*c^2 ≤ 1/8 → |C₀| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2 * |C₀| ≤ K*(coupling strength ε)^2 →
      let ρ := c*ε
      let hρ := mul_pos hc hε
      ρ ≤ r → ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ →
      0 < z → z ≤ 1 → c₀*L^(-(20:ℝ)) ≤ ρ/r → roughThreshold strength L k₀ ≤ z →
      ∀ (q : Fin 0 → ScreeningRadius) (ψ : C(UnitTorus × UnitTorus, ℝ)) {H : ℝ},
      0 < H → (∀ x y, ‖ψ (x,y)‖ ≤ (H/r^2)*coarsePolynomialWeight r x) →
      let μ := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hBinit strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let Z := centeredKernelStatistic μ (fun p : Ω × (Fin 0 → UnitTorusCandidate) ↦
        physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ ht U) ψ univ p.1)
      let qRel := ρ/r
      let u := 1+|Real.log qRel|+|Real.log z|
      μ.real {p | B*H*(u^4*(z/Real.sqrt L+z^2*qRel^2)+z^2*qRel^3) < |Z p|} ≤ 4*Real.exp (-(J*L*z^2)) := by
  obtain ⟨B₀,B₁,γ,hB₀,hB₁,hγ,hBern⟩ :=
    exists_measure_initialQuadraticCellSum_abs_gt_le hm hδ hδsmall hα hc φ W
  obtain ⟨D₀,hD₀,hWeight⟩ := exists_coarseMeshWeight_scaled_sums_le
  let k := 32*Real.pi+5/γ
  let H₀ := φ.radius/c
  have hH₀ : 0 ≤ H₀ := div_nonneg φ.radius_nonneg hc.le
  let Dp := (8*(k+H₀)+3)^4
  let Du := 1+|Real.log c₀|+20+|Real.log strength|+1/2
  let D₁ := B₁*(1+K)^2*strength^2
  let V₀ := (3:ℝ)^6*D₀
  let cabs := 16*Real.exp 5
  let C₁ := Dp*(8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*D₁*Real.sqrt (V₀*(J+1))
  let C₂ := Dp*8*cabs*D₁*(3:ℝ)^6*(J+1)
  let C₃ := B₀*D₀
  have hk : 0 < k := by dsimp only [k]; positivity
  have hγk : 5 ≤ γ*k := by
    dsimp only [k]
    rw [mul_add,show γ*(5/γ) = 5 by field_simp [hγ.ne']]
    exact le_add_of_nonneg_left (by positivity)
  have hDp : 0 ≤ Dp := by dsimp only [Dp]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁,cabs]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂,cabs]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  refine ⟨C₁+C₂+C₃,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (strength^2),
    eventually_nonlinear_logPalette_le_exp hg (show 0 ≤ Dp*Du^4 by positivity)] with L hL hgL hLogPal
  intro N k₀ hN₀ hk₀ Binit ε r z C₀ _ _ hBinit hε hr hε₁ hLog hClear hSize hTerm hSmall ρ hρ
    hρr h₁ hπ hTime hNlow hNhi hz hz₁ hLower hz₀ q ψ H hH hψ μ U ht Z qRel u
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hq : 0 < qRel := div_pos hρ hr
  have hq₁ : qRel ≤ 1 := (div_le_one hr).2 hρr
  have hu : 1 ≤ u := (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  let R := k*u*ρ
  have hRadius : ρ ≤ R/(32*Real.pi) := by
    have hK' : 32*Real.pi ≤ k := le_add_of_nonneg_right (by positivity)
    apply (le_div_iff₀ (by positivity)).2
    exact (mul_le_mul_of_nonneg_left (hK'.trans (le_mul_of_one_le_right hk.le hu)) hρ.le).trans_eq
      (by dsimp only [R]; ring)
  have hR : R+ε*φ.radius ≤ (k*u+H₀)*ρ := by
    apply le_of_eq
    dsimp only [R,H₀,ρ]
    field_simp [hc.ne']
    ring
  obtain ⟨hColour,hPal⟩ := nonlinear_logPalette_ceil_bounds hN₀ hρ
    (show 0 ≤ R+ε*φ.radius by dsimp only [R]; have := φ.radius_nonneg; positivity)
    hk.le hH₀ hu hNlow hR
  let b := ⌈2*(N:ℝ)*(R+ε*φ.radius)⌉₊
  let pal : ℝ := ((2*b+1)^4 : ℕ)
  have hPal' : pal ≤ Dp*u^4 := hPal
  have hPal₀ : 0 ≤ pal := by dsimp only [pal]; positivity
  have hqLog := nonlinear_abs_log_le_of_lower_power hL hc₀ (by norm_num : (0:ℝ) ≤ 20) hLower hq₁
  have hzLow : strength*L^(-(1/2:ℝ)) ≤ z := by
    refine (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (n := k₀) (le_add_of_nonneg_right (Real.log_nonneg hL)))).trans ?_
    simpa only [roughThreshold,show -(1/2:ℝ) = -1/2 by ring] using hz₀
  have hzLog := nonlinear_abs_log_le_of_lower_power hL hg (by norm_num : (0:ℝ) ≤ 1/2) hzLow hz₁
  have hUlog : u ≤ Du*(1+Real.log L) := by
    dsimp only [u,Du]
    nlinarith only [hqLog,hzLog,Real.log_nonneg hL]
  have hCount : pal ≤ Real.exp (L*z^2) := by
    refine hPal'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₀ hUlog 4) hDp).trans ?_)
    rw [mul_pow,← mul_assoc]
    exact hLogPal hk₀ (by simpa only [roughThreshold] using hz₀)
  let τ := (J+1)*L*z^2
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  let v := qRel^4*(∑ u, coarseMeshWeight N r u ^ 2)
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  obtain ⟨hS,hV⟩ := hWeight hN₀ hr hρ hρr hNlow hNhi
  let s := B₁*H*(coupling strength ε+ρ^2 * |C₀|)^2
  let E := H*B₀*qRel^2*(∑ u, coarseMeshWeight N r u)*Real.exp (-(γ*(R/ρ)))
  let a := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*s*Real.sqrt (v*τ) +
    8*cabs*s*((3:ℝ)^6*qRel^2)*τ
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hgsq : (coupling strength ε)^2 = strength^2/L := by
    unfold coupling
    rw [hLog,div_pow,Real.sq_sqrt hL₀.le]
  have hgn : 0 ≤ coupling strength ε := div_nonneg hg.le (Real.sqrt_nonneg _)
  have hg₁ : coupling strength ε ≤ 1 :=
    (sq_le_sq₀ hgn zero_le_one).1 (by rw [hgsq,one_pow]; exact (div_le_one hL₀).2 hgL)
  have hCorr : coupling strength ε+ρ^2 * |C₀| ≤ (1+K)*coupling strength ε := by
    have hgs : (coupling strength ε)^2 ≤ coupling strength ε := by
      simpa only [pow_two] using mul_le_of_le_one_right hgn hg₁
    refine (add_le_add_left (hSmall.trans (mul_le_mul_of_nonneg_left hgs hK)) _).trans_eq (by ring)
  have hs' : s ≤ H*D₁/L := by
    dsimp only [s,D₁]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCorr 2)
      (mul_nonneg hB₁.le hH.le)).trans_eq ?_
    rw [mul_pow,hgsq]
    ring
  have hFinite : μ.real {p | pal*a+E < |Z p|} ≤ 4*pal*Real.exp (-τ) :=
    hBern (b := b) hN₀ hBinit hε hr (L := L) hε₁ hg hClear hSize hTerm hρr h₁ hπ hTime hRadius hNhi hColour
      q ψ hH hτ hψ
  have hQsum : qRel^2*(∑ u, coarseMeshWeight N r u) ≤ D₀*qRel⁻¹^2 := by
    have hS' : qRel^4*(∑ u, coarseMeshWeight N r u) ≤ D₀ := hS
    refine (le_of_eq (show qRel^2*(∑ u, coarseMeshWeight N r u) =
      (qRel^4*(∑ u, coarseMeshWeight N r u))*qRel⁻¹^2 by
      rw [inv_pow]; field_simp [hq.ne']; ring)).trans (mul_le_mul_of_nonneg_right hS' (by positivity))
  have hE : E ≤ H*C₃*(z^2*qRel^3) := by
    have hRad : R/ρ = k*u := by dsimp only [R]; exact mul_div_cancel_right₀ _ hρ.ne'
    have h := nonlinear_locality_exponential_le hq hq₁ hz hz₁ hγk
    dsimp only [E,C₃]
    rw [hRad]
    calc
      _ = (H*B₀)*(qRel^2*(∑ u, coarseMeshWeight N r u)*Real.exp (-γ*(k*u))) := by ring
      _ ≤ H*B₀*(D₀*qRel⁻¹^2)*Real.exp (-γ*(k*u)) := by
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hQsum (Real.exp_nonneg _)) (by positivity)).trans_eq (by ring)
      _ = H*B₀*D₀*(qRel⁻¹^2*Real.exp (-γ*(k*u))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  have hLog₀ : 0 ≤ 1+Real.log L := add_nonneg zero_le_one (Real.log_nonneg hL)
  have hSc : s ≤ H*D₁*(1+Real.log L)^(0:ℕ)/L := by simpa only [pow_zero,mul_one] using hs'
  simpa only [pow_zero,mul_one,C₁,C₂] using measure_bernstein_single_increment_rate Z 0 hH.le hL₀ hz.le
    hq.le hJ.le hu₀ hPal₀ hDp hPal' hCount hv hV hD₁ hD₁ hs hs hLog₀ hSc hs' hC₃ hE hFinite

end FixedMass
