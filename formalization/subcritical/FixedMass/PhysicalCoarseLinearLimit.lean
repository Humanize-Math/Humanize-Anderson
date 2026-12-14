import FixedMass.PhysicalCoarseMeshMGF
import FixedMass.PhysicalCoarseMeshGeometryRates
import FixedMass.PhysicalCoarseMeshVariance
import FixedMass.PhysicalCoarseCovarianceCrude
import FixedMass.PhysicalCoarseCovarianceRates
import FixedMass.CoreStripFiniteUpperVariance

/-! The screened linear estimate of v9, §5.1. The continuation inputs
are the physical gap, rough tail and zero-mode covariance asymptotic
of the same screened law at the cutoff radius. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem physical_coarse_linear_mgf_analysis
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Type*} {l : Filter I} {mass δ α c₀ strength A H : ℝ} {k₀ : ℕ}
    (hMass : 0 < mass) (hδ : 0 < δ) (hα : 0 < α) (hc₀ : 0 < c₀) (hstrength : 0 < strength)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L r ε B C z : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (hr : ∀ i, 0 < r i) (hB : ∀ i, 0 ≤ B i)
    (hScales : ∀ᶠ i in l, r i ≤ 1 ∧ 0 < ε i ∧ 0 < z i ∧ z i ≤ 1)
    (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius)
    (ψ : I → C(UnitTorus × UnitTorus, ℝ))
    (hTest : ∀ᶠ i in l, (∀ x y, ‖ψ i (x,y)‖ ≤ (A/(r i)^2)*coarsePolynomialWeight (r i) x) ∧
      ‖ψ i‖ ≤ A/(r i)^2 ∧
      ∀ ζ : Fin 3 → UnitTorus,
        (∫ x : UnitTorus, |anchoredCoarseCovarianceTest (ψ i) univ x ζ - ψ i (x,x)^2|) ≤
          (A/r i)*uvVertexDiameter (Fin.cons 0 ζ))
    (θ : ℝ) :
    let ρ (i : I) := (L i)^(-20 : ℝ)*r i
    let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let U (i : I) := physicalScreeningOnProduct mass hMass
      (clampedScreeningInitial (hB i) strength (ε i) (C i) (φ.sample W (ε i)) (φ.measurable_sample W (ε i))) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen mass ((ρ i)^2) hMass (pow_pos (hρ i) 2)) ((U i).operator p)
    let ht (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
    let X (i : I) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      kernelPair (V i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ᶠ i in l, screeningScheduleInputReach (q i)+ε i*φ.radius ≤ H*ρ i) →
    (∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt mass hMass (hρ i) δ ((U i).operator p)) →
    (∀ᶠ i in l, ∀ x : UnitTorus,
      (μ i) (physicalRoughKernelGood (ht i) (ρ i) (roughThreshold strength (L i) k₀) (V i) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c₀*(L i)*(roughThreshold strength (L i) k₀)^2)))) →
    let Z (i : I) := centeredKernelStatistic (μ i) (physicalFullKernelCellPairing (ht i) (V i) (ψ i) univ)
    let covariance (i : I) := physicalTestedCovariance (μ i) (X i) (X i)
    let diag (i : I) := ∫ x : UnitTorus, ψ i (x,x)^2
    let normalized (i : I) := Real.log (mgf (Z i) (μ i) (θ*L i*z i)) / (L i*(z i)^2)
    (∀ {v d tol : ℝ}, 0 < tol → 0 ≤ d*v → Tendsto (fun i ↦ (L i : ℂ)*covariance i) l (𝓝 (v:ℂ)) →
      Tendsto diag l (𝓝 d) → ∀ᶠ i in l, normalized i ≤ θ^2/2*(v*d)+tol) ∧
    (∀ {C₀ D₀ : ℝ}, 0 ≤ C₀ → 0 ≤ D₀ →
      (∀ᶠ i in l, ‖(L i:ℂ)*covariance i‖ ≤ C₀) →
      (∀ᶠ i in l, diag i ≤ D₀) →
      ∀ᶠ i in l, normalized i ≤ θ^2/2*Real.exp 1*(2*(Real.sqrt (D₀*C₀+1)+1)^2+(Fintype.card CoarseColour:ℝ)+1)) := by
  intro ρ hρ μ U V ht X hReach hGap hRough
  obtain ⟨Cbox,Clocal,Cstrip,γ,hCbox,hClocal,hCstrip,hγ,hMesh⟩ := exists_log_mgf_physical_coarse_mesh_le
    (P := P) hMass hδ hα
  obtain ⟨Ccov,L₀,hCcov,hL₀min,hCrude⟩ := exists_coarseRelativeCovariance_weighted_bound_of_rough
    (P := P) hMass hδ hα hH hc₀ hstrength hk₀
  let b₀ := 1+65/γ
  let R₀ := 32*Real.pi*(b₀+1)+65/γ
  have hb₀ : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hγb : 65 ≤ γ*b₀ := by dsimp only [b₀]; rw [mul_add,mul_one,mul_div_cancel₀ _ hγ.ne']; linarith only [hγ]
  have hγR : 65 ≤ γ*R₀ := by
    dsimp only [R₀]
    rw [mul_add,mul_div_cancel₀ _ hγ.ne']
    exact le_add_of_nonneg_left (by positivity)
  let p := 2*k₀+20
  let Cs := 2*R₀+2*H+1
  let Cc := Ccov*strength^2
  let Cup := Cstrip*A^2*Cs
  let Ca := (2*Cup*Cc+2)
  let Cerr := A*Cc
  let Z (i : I) := centeredKernelStatistic (μ i) (physicalFullKernelCellPairing (ht i) (V i) (ψ i) univ)
  let Crel (i : I) := physicalRelativeCumulant (μ i) (ht i) (fun _ ↦ V i) coarseCovarianceOrder
  let relNorm (i : I) := ∫ ζ, uvScaledExteriorWeight (ρ i) 8 ζ * ‖Crel i ζ‖
  let diag (i : I) := ∫ x : UnitTorus, ψ i (x,x)^2
  let covMass (i : I) := physicalTestedCovariance (μ i) (X i) (X i)
  let varZ (i : I) := variance (Z i) (μ i)
  let ℓZ (i : I) := Real.log (mgf (Z i) (μ i) (θ*L i*z i))
  let e (i : I) := Cerr*(1+Real.log (L i))^p*(L i)^(-21 : ℝ)
  have he : Tendsto (fun i ↦ L i*e i) l (𝓝 0) := (tendsto_coarse_scaled_diagonal_error Cerr p).comp hL
  have hScale : ∀ᶠ i in l, 1 ≤ L i ∧ r i ≤ 1 ∧ 0 < ε i ∧ 0 < z i ∧ z i ≤ 1 ∧
      ρ i ≤ r i ∧ ρ i ≤ 1 ∧ 2*Real.pi*ρ i ≤ 1 ∧ 4*(α*(ρ i)^2) ≤ 1 := by
    have hT := (tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp hL
    have hT₁ := (hT.const_mul (2*Real.pi)).eventually_le_const (by rw [mul_zero]; norm_num : (2*Real.pi)*0 < 1)
    have hT₂ := ((hT.pow 2).const_mul (4*α)).eventually_le_const
      (by rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]; norm_num : (4*α)*(0:ℝ)^2 < 1)
    filter_upwards [hL.eventually_ge_atTop (1:ℝ),hScales,hT₁,hT₂] with i hi hSi hb hc
    have hRat : (L i)^(-20 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hi (by norm_num)
    have hρr : ρ i ≤ r i := mul_le_of_le_one_left (hr i).le hRat
    have hρq : ρ i ≤ (L i)^(-20 : ℝ) := mul_le_of_le_one_right (by positivity) hSi.1
    have hTime : 4*(α*(ρ i)^2) ≤ 1 := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hρ i).le hρq 2)
        (show 0 ≤ 4*α by positivity)).trans hc
    exact ⟨hi,hSi.1,hSi.2.1,hSi.2.2.1,hSi.2.2.2,hρr,hρr.trans hSi.1,
      (mul_le_mul_of_nonneg_left hρq (by positivity)).trans hb,hTime⟩
  have hCrel : ∀ᶠ i in l, relNorm i ≤ Cc*(1+Real.log (L i))^p*(L i)^(-1 : ℝ) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ ζ, ‖Crel i ζ‖ ≤ D := by
    filter_upwards [hL.eventually_ge_atTop L₀,hScale,hReach,hGap,hRough] with i hBig hSi hRi hGi hTi
    obtain ⟨hRaw,D,hD,hDb⟩ := hCrude φ W (hB i) hSi.2.2.1 (hρ i) hBig hSi.2.2.2.2.2.2.1
      hSi.2.2.2.2.2.2.2.1 hSi.2.2.2.2.2.2.2.2 (C i) (q i) hRi hGi hTi
    refine ⟨hRaw.trans_eq ?_,D,hD,hDb⟩
    rw [coarse_coupling_sq_eq (hL₀ i)]
    dsimp only [Cc,p]
    ring
  have hDiff : ∀ᶠ i in l, ‖(varZ i : ℂ) - (diag i : ℂ)*covMass i‖ ≤ e i := by
    filter_upwards [hScale,hGap,hTest,hCrel] with i hSi hGi hTi hCi
    obtain ⟨D,hD,hDb⟩ := hCi.2
    have h := variance_physicalCoarseCenteredPairing_diagonal_error_zeroMode hMass (hρ i) hδ hα
      (hB i) hSi.2.2.1 hSi.2.2.2.2.2.2.1 hSi.2.2.2.2.2.2.2.1 hSi.2.2.2.2.2.2.2.2 φ W
      strength (C i) (L i) (q i) (ψ i) (div_nonneg hA (hr i).le) hTi.2.2 hGi hD hDb
    have hEq : A/r i*ρ i = A*(L i)^(-20 : ℝ) := by dsimp only [ρ]; field_simp [(hr i).ne']; ring
    rw [hEq] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hCi.1
      (mul_nonneg hA (Real.rpow_nonneg (hL₀ i).le _))).trans_eq ?_)
    dsimp only [e,Cerr]
    have hPow : (L i)^(-20 : ℝ)*(L i)^(-1 : ℝ) = (L i)^(-21 : ℝ) := by
      rw [← Real.rpow_add (hL₀ i)]
      congr 1
      norm_num
    rw [← hPow]
    ring
  have hGeom := hL.eventually (eventually_exists_periodic_coarse_box_sizes_log hH hR₀)
  let ar := Cbox*A*((2*b₀)^4*2^4)
  have hAr : 0 ≤ ar := by dsimp only [ar]; positivity
  have hTilt := hL.eventually (eventually_coarse_mesh_log_tilts θ (Fintype.card CoarseColour : ℝ) ar 4
    (Nat.cast_nonneg _) hAr)
  have hLocal := hL.eventually (eventually_coarse_mesh_error_absorbs_logPower (Clocal*A*(1+(2*b₀)^4)) 4)
  have hFin : ∀ᶠ i in l, ∃ E S T : ℝ, 0 ≤ T ∧ 0 ≤ E ∧ E ≤ (L i)^(-20 : ℝ) ∧
      0 ≤ S ∧ S ≤ Ca*(1+Real.log (L i))^(p+1)*(L i)^(-3 : ℝ) ∧
      |Real.sqrt (varZ i)-Real.sqrt T| ≤ Real.sqrt S+E ∧
      ℓZ i ≤ (θ*L i*z i)^2/2*Real.exp ((L i)⁻¹) *
        ((1-2/Real.sqrt (L i))⁻¹*T+((Fintype.card CoarseColour : ℝ)*Real.sqrt (L i))*S+Real.sqrt (L i)*E^2) := by
    filter_upwards [hScale,hGap,hTest,hCrel,hReach,hGeom,hTilt,hLocal,hL.eventually_ge_atTop (Real.exp 1)] with
      i hSi hGi hTi hCi hRi hGe hTt hLo hLi
    rcases hSi with ⟨hLi₀,hr₁,hε,hz,hz₁,hρr,hρ₁,hπρ,htime⟩
    have hLog₁ : 1 ≤ Real.log (L i) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLi
    have hLog := zero_le_one.trans hLog₁
    let b := b₀*Real.log (L i)
    let R := (R₀*Real.log (L i))*ρ i
    let M := R+screeningScheduleInputReach (q i)
    let Reach := M+ε i*φ.radius
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have hR : 0 ≤ R := mul_nonneg (mul_nonneg hR₀ hLog) (hρ i).le
    have hInput : 0 ≤ screeningScheduleInputReach (q i) :=
      Finset.sum_nonneg fun j _ ↦ ((q i) j).inputReach_nonneg
    have hM : 0 ≤ M := add_nonneg hR hInput
    have hReach₀ : 0 ≤ Reach := add_nonneg hM (mul_nonneg hε.le φ.radius_nonneg)
    have hReach₁ : Reach ≤ (R₀*Real.log (L i)+H)*ρ i := by dsimp only [Reach,M,R]; linarith only [hRi]
    have hRadius : ρ i ≤ R/(32*Real.pi) := by
      apply (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).2
      have hR₁ : 32*Real.pi ≤ R₀*Real.log (L i) := by
        have hR' : 32*Real.pi ≤ R₀ := by dsimp only [R₀]; nlinarith only [Real.pi_pos,hb₀,div_nonneg (by norm_num : (0:ℝ) ≤ 65) hγ.le]
        exact hR'.trans (le_mul_of_one_le_right hR₀ hLog₁)
      exact (show ρ i*(32*Real.pi) = (32*Real.pi)*ρ i by ring).trans_le
        (mul_le_mul_of_nonneg_right hR₁ (hρ i).le)
    have hBoth : ρ i/2+b*ρ i ≤ R/(32*Real.pi) := by
      apply (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).2
      have h : (1/2+b)*(32*Real.pi) ≤ R₀*Real.log (L i) := by
        dsimp only [b,R₀]
        have h₁ := mul_le_mul_of_nonneg_right hLog₁ (show 0 ≤ 32*Real.pi by positivity)
        have h₂ : 0 ≤ 65/γ*Real.log (L i) := by positivity
        nlinarith only [h₁,h₂,Real.pi_pos]
      exact (show (ρ i / 2 + b * ρ i) * (32 * Real.pi) = ((1/2+b)*(32*Real.pi))*ρ i by ring).trans_le
        (mul_le_mul_of_nonneg_right h (hρ i).le)
    obtain ⟨n,s,hn,hm,hs,hNₗ,hNᵤ,hBox,hsₗ,hCap,hsRate⟩ := hGe (hr i) hr₁ rfl hReach₀ hReach₁
    let m := ⌈(L i)^2⌉₊
    obtain ⟨D,hD,hDb⟩ := hCi.2
    letI : Fact (0 < (1:ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
    obtain ⟨T,hT,hE₀,hS₀,hStd,hMGF⟩ := hMesh hn hm hs φ W (hB i) hε (hr i) (hρ i) hM hA
      hρr hρ₁ hπρ htime hRadius hb hBoth hNₗ hNᵤ hBox hReach₀ hsₗ hCap strength (C i) (L i) (q i)
      le_rfl hGi (ψ i) hTi.1 hTi.2.1 hD hDb
    let E := Clocal*A*(r i/ρ i)^2*(Real.exp (-γ*b)+(2*b)^4*Real.exp (-γ*(R/ρ i)))
    let Amp := Cbox*A*(ρ i/r i)^2*(2*b)^4*(m : ℝ)^4
    let S := 2*(Cstrip*A^2*((s : ℝ)/(m : ℝ))*relNorm i)+2*E^2
    have hRatio : ρ i/r i = (L i)^(-20 : ℝ) := by dsimp only [ρ]; field_simp [(hr i).ne']
    have hInv : r i/ρ i = ((L i)^(-20 : ℝ))⁻¹ := by rw [← hRatio,inv_div]
    have hRad : R/ρ i = R₀*Real.log (L i) := by dsimp only [R]; field_simp [(hρ i).ne']
    have hEl : E ≤ (L i)^(-20 : ℝ) := by
      dsimp only [E,b]
      rw [hInv,hRad,mul_assoc]
      exact ((mul_le_mul_of_nonneg_left (coarse_mesh_error_rate hLi₀ hb₀ hγb hγR) (by positivity)).trans_eq
        (by ring)).trans hLo
    have hAmpl : Amp ≤ ar*(1+Real.log (L i))^4*(L i)^(-32 : ℝ) := by
      dsimp only [Amp,b,m]
      rw [hRatio]
      simp only [mul_assoc (Cbox*A)]
      exact (mul_le_mul_of_nonneg_left (coarse_mesh_amplitude_rate hLi₀ hb₀) (by positivity)).trans_eq
        (by dsimp only [ar]; ring)
    have hSl : S ≤ Ca*(1+Real.log (L i))^(p+1)*(L i)^(-3 : ℝ) := by
      have hSs : Cstrip*A^2*((s : ℝ)/(m : ℝ)) ≤ Cup*(1+Real.log (L i))*(L i)^(-2 : ℝ) := by
        exact (mul_le_mul_of_nonneg_left hsRate (by positivity)).trans_eq (by dsimp only [Cup,Cs]; ring)
      have hrn : 0 ≤ relNorm i := integral_nonneg fun ζ ↦
        mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le (hρ i) 8 ζ)) (norm_nonneg _)
      have h := coarse_mesh_stripVariance_rate p hLi₀ (show 0 ≤ Cc by dsimp only [Cc]; positivity)
        (show 0 ≤ Cup by dsimp only [Cup,Cs]; positivity)
        (show 0 ≤ Cstrip*A^2*((s : ℝ)/(m : ℝ)) by positivity) hrn hSs hCi.1 hE₀ hEl
      simpa only [S,Ca,E,mul_assoc] using h
    obtain ⟨hh,hTx,hTy,hTe⟩ := hTt hz hz₁ (show 0 ≤ Amp by dsimp only [Amp]; positivity) hAmpl hE₀ hEl
    exact ⟨E,S,T,hT,hE₀,hEl,hS₀,hSl,hStd,hMGF (θ*L i*z i) hh hTx hTy hTe⟩
  intro Z' covMass' diag' normalized
  constructor
  · intro v d tol htol hvd hCov hDiag
    exact eventually_normalized_log_mgf_of_coarse_mesh_bounds L z diag varZ e ℓZ covMass
      (p+1) htol hvd hL (hScales.mono fun _ h ↦ h.2.2.1.ne') hCov hDiag he hDiff hFin
  · intro C₀ D₀ hC₀ hD₀ hCov hDiag
    have hUpper : ∀ᶠ i in l, L i*varZ i ≤ D₀*C₀+1 := by
      filter_upwards [hDiff,he.eventually (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)),hCov,hDiag] with i hi hErr hCov' hDiag'
      have hDiag₀ : 0 ≤ diag i := integral_nonneg fun _ ↦ sq_nonneg _
      have hErr' : L i*e i ≤ 1 := hErr.le
      have hScaleErr : ‖(L i:ℂ)*((varZ i:ℂ)-(diag i:ℂ)*covMass i)‖ ≤ L i*e i := by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hL₀ i).le]
        exact mul_le_mul_of_nonneg_left hi (hL₀ i).le
      have hScaleCov : ‖(diag i:ℂ)*((L i:ℂ)*covMass i)‖ ≤ (diag i)*C₀ := by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hDiag₀]
        exact mul_le_mul_of_nonneg_left hCov' hDiag₀
      calc
        _ ≤ |L i*varZ i| := le_abs_self _
        _ = ‖(L i:ℂ)*(varZ i:ℂ)‖ := by rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
        _ ≤ ‖(L i:ℂ)*((varZ i:ℂ)-(diag i:ℂ)*covMass i)‖+‖(diag i:ℂ)*((L i:ℂ)*covMass i)‖ := by
          rw [show (L i:ℂ)*(varZ i:ℂ) = (L i:ℂ)*((varZ i:ℂ)-(diag i:ℂ)*covMass i)+
            (diag i:ℂ)*((L i:ℂ)*covMass i) by ring]
          exact norm_add_le _ _
        _ ≤ 1+D₀*C₀ := add_le_add (hScaleErr.trans hErr') (hScaleCov.trans (mul_le_mul_of_nonneg_right hDiag' hC₀))
        _ = _ := add_comm _ _
    exact eventually_normalized_log_mgf_of_coarse_mesh_upper_variance L z varZ ℓZ
      (p+1) (by dsimp only [Ca,Cup,Cs,Cc]; positivity) (by positivity) (Nat.cast_nonneg _)
      hL (hScales.mono fun _ h ↦ h.2.2.1.ne') hUpper hFin

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 3000 in
theorem eventually_normalized_log_mgf_physical_coarse_linear_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Type*} {l : Filter I} {mass δ α c₀ strength A H : ℝ} {k₀ : ℕ}
    (hMass : 0 < mass) (hδ : 0 < δ) (hα : 0 < α) (hc₀ : 0 < c₀) (hstrength : 0 < strength)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L r ε B C z : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (hr : ∀ i, 0 < r i) (hB : ∀ i, 0 ≤ B i)
    (hScales : ∀ᶠ i in l, r i ≤ 1 ∧ 0 < ε i ∧ 0 < z i ∧ z i ≤ 1)
    (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius)
    (ψ : I → C(UnitTorus × UnitTorus, ℝ))
    (hTest : ∀ᶠ i in l, (∀ x y, ‖ψ i (x,y)‖ ≤ (A/(r i)^2)*coarsePolynomialWeight (r i) x) ∧
      ‖ψ i‖ ≤ A/(r i)^2 ∧
      ∀ ζ : Fin 3 → UnitTorus,
        (∫ x : UnitTorus, |anchoredCoarseCovarianceTest (ψ i) univ x ζ - ψ i (x,x)^2|) ≤
          (A/r i)*uvVertexDiameter (Fin.cons 0 ζ))
    {θ v d tol : ℝ} (htol : 0 < tol) (hvd : 0 ≤ d*v)
    (hDiag : Tendsto (fun i ↦ ∫ x : UnitTorus, ψ i (x,x)^2) l (𝓝 d)) :
    let ρ (i : I) := (L i)^(-20 : ℝ)*r i
    let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let U (i : I) := physicalScreeningOnProduct mass hMass
      (clampedScreeningInitial (hB i) strength (ε i) (C i) (φ.sample W (ε i)) (φ.measurable_sample W (ε i))) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen mass ((ρ i)^2) hMass (pow_pos (hρ i) 2)) ((U i).operator p)
    let ht (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
    let X (i : I) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      kernelPair (V i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ᶠ i in l, screeningScheduleInputReach (q i)+ε i*φ.radius ≤ H*ρ i) →
    (∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt mass hMass (hρ i) δ ((U i).operator p)) →
    (∀ᶠ i in l, ∀ x : UnitTorus,
      (μ i) (physicalRoughKernelGood (ht i) (ρ i) (roughThreshold strength (L i) k₀) (V i) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c₀*(L i)*(roughThreshold strength (L i) k₀)^2)))) →
    Tendsto (fun i ↦ (L i : ℂ)*physicalTestedCovariance (μ i) (X i) (X i)) l (𝓝 (v : ℂ)) →
    ∀ᶠ i in l, let Z := centeredKernelStatistic (μ i) (physicalFullKernelCellPairing (ht i) (V i) (ψ i) univ)
      Real.log (mgf Z (μ i) (θ*L i*z i)) / (L i*(z i)^2) ≤ θ^2/2*(v*d)+tol := by
  intro ρ hρ μ U V ht X hReach hGap hRough hCov
  exact (physical_coarse_linear_mgf_analysis hMass hδ hα hc₀ hstrength hA hH hk₀ φ W L r ε B C z hL₀ hL
    hr hB hScales N q ψ hTest θ hReach hGap hRough).1 htol hvd hCov hDiag

end FixedMass
