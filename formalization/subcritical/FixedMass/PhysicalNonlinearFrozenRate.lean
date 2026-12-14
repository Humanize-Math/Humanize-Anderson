import FixedMass.PhysicalNonlinearFrozenMeshBound
import FixedMass.PhysicalNonlinearMeshRates
import FixedMass.TerminalGoodEvent
import FixedMass.NonlinearBernsteinScalarRate

/-! The fixed-interval physical ordinary-flow concentration rate in v9,
with the actual logarithmic colour count and localization cost. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem eventually_measure_physicalFrozenNonlinearIntervalCellSum_rate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ strength c₀ J H₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hc₀ : 0 < c₀) (hJ : 0 < J) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {N n k₀ : ℕ} (hN₀ : 0 < N) (hk₀ : 1 ≤ k₀) (φ : UnitTorusMollifier)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε ρ r r₀ z a₀ b₀ : ℝ} [Fact (0 < (1 : ℝ)/r)],
      (hB : 0 ≤ B) → (0 < ε) → (hρ : 0 < ρ) → (0 < r) → (hr₀ : 0 < r₀) → (0 < z) → z ≤ 1 → ρ ≤ r →
      a₀ ≤ b₀ → b₀-a₀ ≤ 1 →
      (∀ s ∈ Ioc a₀ b₀, let ρs := r₀*Real.exp s;
        1/(N:ℝ) ≤ ρs ∧ ρs ≤ ρ ∧ ρs ≤ 1/2 ∧ 2*Real.pi*ρs ≤ 1 ∧ 4*(α*ρs^2) ≤ 1) →
      ρ/2 ≤ 1/(N : ℝ) → 1/(N : ℝ) ≤ ρ → c₀*L^(-(20:ℝ)) ≤ ρ/r →
      roughThreshold strength L k₀ ≤ z → roughThreshold strength L k₀ ≤ z₁ →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q+ε*φ.radius ≤ H₀*ρ →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ s ∈ Ioc a₀ b₀, ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ (U.operator p)) →
      (∀ s ∈ Ioc a₀ b₀, ∀ (x : UnitTorus) (t : ℝ), t ∈ Icc (roughThreshold strength L k₀) z₁ →
        μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos s))))
          (r₀*Real.exp s) t (ordinaryEffectivePath hm r₀ U.operator s) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*t^2)))) →
      ∀ (ψ : ℝ → C(UnitTorus × UnitTorus, ℝ)), Measurable (fun p : ℝ × (UnitTorus × UnitTorus) ↦ ψ p.1 p.2) →
      ∀ {H : ℝ}, 0 < H →
      (∀ s ∈ Ioc a₀ b₀, ∀ x y, ‖ψ s (x,y)‖ ≤ (H/r^2)*coarsePolynomialWeight r x) →
      let Z := centeredKernelStatistic μ (fun p : Ω × (Fin n → UnitTorusCandidate) ↦
        ∫ s in a₀..b₀, physicalFrozenNonlinearPairing hm hr₀ hα U.operator (fun p ↦ ψ p.1 p.2) univ s p)
      let qRel := ρ/r
      let u := 1+|Real.log qRel|+|Real.log z|
      μ.real {p | C*H*(u^4*((z/Real.sqrt L)*(1+Real.log L)^(2*k₀)+z^2*qRel^2)+z^2*qRel^3) <
        |Z p|} ≤ 4*Real.exp (-(J*L*z^2)) := by
  obtain ⟨B₀,B₁,D,γ,hB₀,hB₁,hD,hγ,hMesh⟩ :=
    exists_measure_physicalFrozenNonlinearIntervalCellSum_abs_gt_le (P := P) hm hδ hα hα' hc hA hz₁
  obtain ⟨D₀,hD₀,hWeight⟩ := exists_coarseMeshWeight_scaled_sums_le
  let k := 32*Real.pi+5/γ
  have hk : 0 < k := by dsimp only [k]; positivity
  have hγk : 5 ≤ γ*k := by
    dsimp only [k]
    rw [mul_add,show γ*(5/γ) = 5 by field_simp [hγ.ne']]
    exact le_add_of_nonneg_left (by positivity)
  let Dp := (8*(k+H₀)+3)^4
  let Du := 1+|Real.log c₀|+20+|Real.log strength|+1/2
  let cabs := 16*Real.exp 5
  let T₀ := B₁*(2*strength^2+4*D^2)
  let D₁ := B₁*4*D^2
  let V₀ := (3:ℝ)^6*D₀
  let C₁ := Dp*(8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*T₀*Real.sqrt (V₀*(J+1))
  let C₂ := Dp*8*cabs*D₁*(3:ℝ)^6*(J+1)
  let C₃ := B₀*D₀
  have hDp : 0 ≤ Dp := by dsimp only [Dp]; positivity
  have hDu : 0 ≤ Du := by dsimp only [Du]; positivity
  have hT₀ : 0 ≤ T₀ := by dsimp only [T₀]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  have hV₀ : 0 ≤ V₀ := by dsimp only [V₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁,cabs]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂,cabs]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  refine ⟨C₁+C₂+C₃,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_nonlinear_logPalette_le_exp hstrength (show 0 ≤ Dp*Du^4 by positivity)] with L hL hLogPal
  intro N n k₀ hN₀ hk₀ φ W B ε ρ r r₀ z a₀ b₀ _ hB hε hρ hr hr₀ hz hz₁' hρr hab hAb hGeom hNlow hNhi hLower
    hz₀ hzUpper counterterm q hReach μ U hGap hTail ψ hψm H hH hψ Z qRel u
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hq : 0 < qRel := div_pos hρ hr
  have hq₁ : qRel ≤ 1 := (div_le_one hr).2 hρr
  have hu : 1 ≤ u := by
    dsimp only [u]
    exact le_add_of_nonneg_right (abs_nonneg _) |>.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  let R := k*u*ρ
  let M := R+screeningScheduleInputReach q
  have hM : 0 ≤ M := by
    have h : 0 ≤ screeningScheduleInputReach q := by
      unfold screeningScheduleInputReach
      exact Finset.sum_nonneg fun i _ ↦ (q i).inputReach_nonneg
    exact add_nonneg (by dsimp only [R]; positivity) h
  have hRadius : ρ ≤ R/(32*Real.pi) := by
    have hK : 32*Real.pi ≤ k := le_add_of_nonneg_right (by positivity)
    apply (le_div_iff₀ (by positivity)).2
    refine (mul_le_mul_of_nonneg_left (hK.trans (le_mul_of_one_le_right hk.le hu)) hρ.le).trans_eq ?_
    dsimp only [R]
    ring
  have hM' : M+ε*φ.radius ≤ (k*u+H₀)*ρ := by
    dsimp only [M,R]
    linarith only [hReach,show (k*u+H₀)*ρ = k*u*ρ+H₀*ρ by ring]
  obtain ⟨hColour,hPal⟩ := nonlinear_logPalette_ceil_bounds hN₀ hρ
    (show 0 ≤ M+ε*φ.radius by have := φ.radius_nonneg; positivity) hk.le hH₀ hu hNlow hM'
  let b := ⌈2*(N : ℝ)*(M+ε*φ.radius)⌉₊
  let pal : ℝ := ((2*b+1)^4 : ℕ)
  have hPal' : pal ≤ Dp*u^4 := hPal
  have hPal₀ : 0 ≤ pal := by dsimp only [pal]; positivity
  have hqLog := nonlinear_abs_log_le_of_lower_power hL hc₀ (by norm_num : (0:ℝ) ≤ 20) hLower hq₁
  have hzLow : strength*L^(-(1/2:ℝ)) ≤ z := by
    refine (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (n := k₀) (le_add_of_nonneg_right (Real.log_nonneg hL)))).trans ?_
    simpa only [roughThreshold,show -(1/2:ℝ) = -1/2 by ring] using hz₀
  have hzLog := nonlinear_abs_log_le_of_lower_power hL hstrength (by norm_num : (0:ℝ) ≤ 1/2) hzLow hz₁'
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
  let T := B₁*H*(2*(roughThreshold strength L k₀)^2+4*D^2/L)
  let D' := B₁*H*(4*D^2/L)
  let E := H*B₀*qRel^2*(∑ u, coarseMeshWeight N r u)*Real.exp (-(γ*(R/ρ)))
  let a := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*T*Real.sqrt (v*τ) +
    8*cabs*D'*((3:ℝ)^6*qRel^2)*τ
  have hLog₀ : 0 ≤ 1+Real.log L := add_nonneg zero_le_one (Real.log_nonneg hL)
  have hZ₀ : 0 ≤ roughThreshold strength L k₀ := by
    dsimp only [roughThreshold]
    positivity
  have hBern : μ.real {p | pal*a+E < |Z p|} ≤ 4*pal*Real.exp (-τ) :=
    hMesh (N := N) (n := n) (b := b) hN₀ φ W (R := R) (M := M) (L := L) hB hε hr hr₀ hρ hL₀ hZ₀ hzUpper hM hρr hab hAb hRadius hNhi hGeom hColour
      strength counterterm q le_rfl hGap hTail ψ hψm hH hτ hψ
  let logp := (1+Real.log L)^(2*k₀)
  have hLogp : 1 ≤ logp := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hL))
  have hZeq : (roughThreshold strength L k₀)^2 = strength^2*logp/L := by
    exact (eq_div_iff hL₀.ne').2 (by rw [mul_comm]; exact finalRoughThreshold_normalization hL₀ k₀)
  have hT : T ≤ H*T₀*logp/L := by
    dsimp only [T,T₀]
    rw [hZeq]
    have h := le_mul_of_one_le_right (show 0 ≤ 4*D^2/L by positivity) hLogp
    refine (mul_le_mul_of_nonneg_left (add_le_add_left h _) (by positivity)).trans_eq ?_
    ring
  have hDa : D' ≤ H*D₁/L := le_of_eq (by dsimp only [D',D₁]; ring)
  have hT₀' : 0 ≤ T := by dsimp only [T]; positivity
  have hD₀' : 0 ≤ D' := by dsimp only [D']; positivity
  have hQsum : qRel^2*(∑ u, coarseMeshWeight N r u) ≤ D₀*qRel⁻¹^2 := by
    have hS' : qRel^4*(∑ u, coarseMeshWeight N r u) ≤ D₀ := hS
    have h := mul_le_mul_of_nonneg_right hS' (show 0 ≤ qRel⁻¹^2 by positivity)
    refine (le_of_eq (show qRel^2*(∑ u, coarseMeshWeight N r u) =
      (qRel^4*(∑ u, coarseMeshWeight N r u))*qRel⁻¹^2 by
      rw [inv_pow]; field_simp [hq.ne']; ring)).trans h
  have hE : E ≤ H*C₃*(z^2*qRel^3) := by
    have hRad : R/ρ = k*u := by
      dsimp only [R]
      exact mul_div_cancel_right₀ _ hρ.ne'
    have h := nonlinear_locality_exponential_le hq hq₁ hz hz₁' hγk
    dsimp only [E,C₃]
    rw [hRad,← neg_mul]
    calc
      _ = (H*B₀)*(qRel^2*(∑ u, coarseMeshWeight N r u)*Real.exp (-γ*(k*u))) := by ring
      _ ≤ H*B₀*(D₀*qRel⁻¹^2)*Real.exp (-γ*(k*u)) := by
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hQsum (Real.exp_nonneg _)) (by positivity)).trans_eq (by ring)
      _ = H*B₀*D₀*(qRel⁻¹^2*Real.exp (-γ*(k*u))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  exact measure_bernstein_single_increment_rate Z (2*k₀) hH.le hL₀ hz.le hq.le hJ.le hu₀ hPal₀ hDp
    hPal' hCount hv hV hT₀ hD₁ hT₀' hD₀'
    hLog₀ hT hDa hC₃ hE hBern

end FixedMass
