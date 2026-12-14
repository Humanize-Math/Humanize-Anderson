import FixedMass.CoreStripPhysicalRates
import FixedMass.PhysicalMarkedStateMeshTail

/-! At the relative starting radius \(L^{-20}\), the deterministic
marked-cell bound tends to zero at every prescribed exponential cost. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem tendsto_markedMesoscopicStart_threshold (B H : ℝ) {γ J : ℝ}
    (hγ : 0 < γ) (hJ : 0 ≤ J) :
    Tendsto (fun L : ℝ =>
      B*H*(Real.exp (-(γ*(1+Real.log L)))+(1+Real.log L)^4*(L^(-20:ℝ))^2*
        Real.sqrt ((J+1)*L))) atTop (𝓝 0) := by
  have hFirst : Tendsto (fun L : ℝ => Real.exp (-(γ*(1+Real.log L)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hγ).const_mul (Real.exp (-γ))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    rw [Real.rpow_def_of_pos hL,← Real.exp_add]
    congr 1
    ring
  have hSecond : Tendsto (fun L : ℝ => (1+Real.log L)^4*(L^(-20:ℝ))^2*Real.sqrt ((J+1)*L))
      atTop (𝓝 0) := by
    have h := (tendsto_coarse_logPower_mul_rpow 4 (a := 79/2) (by norm_num)).const_mul (Real.sqrt (J+1))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have hJ₀ : 0 ≤ J+1 := by positivity
    rw [Real.sqrt_mul hJ₀,Real.sqrt_eq_rpow L,← Real.rpow_mul_natCast hL.le]
    have hPow : L^((-20:ℝ)*(2:ℕ))*L^(1/2:ℝ) = L^(-(79/2):ℝ) := by
      rw [← Real.rpow_add hL]
      congr 1
      norm_num
    rw [← hPow]
    ring
  simpa only [add_zero,mul_zero] using ((hFirst.add hSecond).const_mul (B*H))

theorem eventually_markedMesoscopicStart_probability_prefactor {D J : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, 2*D*(1+Real.log L)^4*Real.exp (-((J+1)*L)) ≤ Real.exp (-(J*L)) := by
  have hDecay : Tendsto (fun L : ℝ => (2*D)*L^4*Real.exp (-L)) atTop (𝓝 0) := by
    simpa only [← mul_assoc,mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul (2*D)
  filter_upwards [eventually_ge_atTop (1:ℝ),hDecay.eventually (Iio_mem_nhds zero_lt_one)] with L hL hExp
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLog := Real.log_le_sub_one_of_pos hL₀
  have hA : 0 ≤ 1+Real.log L := add_nonneg zero_le_one (Real.log_nonneg hL)
  have hPow : (1+Real.log L)^4 ≤ L^4 := pow_le_pow_left₀ hA (by linarith only [hLog]) 4
  rw [show -((J+1)*L) = -L+ -(J*L) by ring,Real.exp_add]
  calc
    _ = (2*D*(1+Real.log L)^4*Real.exp (-L))*Real.exp (-(J*L)) := by ring
    _ ≤ (2*D*L^4*Real.exp (-L))*Real.exp (-(J*L)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow (mul_nonneg (by norm_num) hD)) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp.le (Real.exp_nonneg (-(J*L)))

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_measure_physicalMarked_mesoscopic_state_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Type*} {l : Filter I} {m δ α T J H : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hT : 0 ≤ T) (hJ : 0 ≤ J) (hH : 0 < H)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L r ε Bclamp C : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (hr : ∀ i, 0 < r i) (hε : ∀ i, 0 < ε i) (hB : ∀ i, 0 ≤ Bclamp i)
    (strength : ℝ) {N : I → ℕ} (q : ∀ i, Fin (N i) → ScreeningRadius)
    (ψ : I → C(UnitTorus × UnitTorus, ℝ)) :
    let ρ (i : I) := (L i)^(-20:ℝ)*r i
    let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let U (i : I) := physicalScreeningOnProduct m hm
      (clampedScreeningInitial (hB i) strength (ε i) (C i) (φ.sample W (ε i))
        (φ.measurable_sample W (ε i))) (q i)
    let Z (i : I) := centeredKernelStatistic (μ i) (physicalMarkedStateCellPairing hm (hρ i) hα (U i) (ψ i) univ)
    (∀ᶠ i in l, r i ≤ 1/2 ∧ 2*Real.pi*r i ≤ 1 ∧ 4*(α*(r i)^2) ≤ 1 ∧
      screeningScheduleInputReach (q i)+ε i*φ.radius ≤ T*ρ i) →
    (∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt m hm (hρ i) δ ((U i).operator p)) →
    (∀ᶠ i in l, ∀ x y, ‖ψ i (x,y)‖ ≤ H/(r i)^4*coarsePolynomialWeight (r i) x) →
    ∃ E : I → ℝ, Tendsto E l (𝓝 0) ∧ ∀ᶠ i in l,
      μ i {ω | E i < |Z i ω|} ≤ ENNReal.ofReal (Real.exp (-(J*L i))) := by
  intro ρ hρ μ U Z hGeom hGap hWeight
  obtain ⟨B,γ,D,hB₀,hγ,hD,hTail⟩ := exists_measure_physicalMarkedStatePairing_abs_gt_le
    (P := P) hm hδ hα hT
  let e (x : ℝ) := B*H*(Real.exp (-(γ*(1+Real.log x)))+(1+Real.log x)^4*(x^(-20:ℝ))^2*
    Real.sqrt ((J+1)*x))
  refine ⟨e ∘ L,(tendsto_markedMesoscopicStart_threshold B H hγ hJ).comp hL,?_⟩
  filter_upwards [hL.eventually_ge_atTop (1:ℝ),hGeom,hGap,hWeight,
    hL.eventually (eventually_markedMesoscopicStart_probability_prefactor (J := J) hD)] with i hi hg hG hψ hExp
  let n₀ := 1+Real.log (L i)
  let τ := (J+1)*L i
  have hn₀ : 1 ≤ n₀ := le_add_of_nonneg_right (Real.log_nonneg hi)
  have hτ : 0 ≤ τ := mul_nonneg (by positivity) (hL₀ i).le
  have hρr : ρ i ≤ r i := mul_le_of_le_one_left (hr i).le
    (Real.rpow_le_one_of_one_le_of_nonpos hi (by norm_num))
  have hHalf : ρ i ≤ 1/2 := hρr.trans hg.1
  have hOne : ρ i ≤ 1 := hHalf.trans (by norm_num)
  have hπ : 2*Real.pi*ρ i ≤ 1 := (mul_le_mul_of_nonneg_left hρr (by positivity)).trans hg.2.1
  have hTime : 4*(α*(ρ i)^2) ≤ 1 := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hρ i).le hρr 2) hα.le) (by norm_num)).trans hg.2.2.1
  let M := ⌈1/(ρ i)⌉₊
  have hMle : 1/(ρ i) ≤ (M:ℝ) := Nat.le_ceil _
  have hMreal : 0 < (M:ℝ) := (div_pos one_pos (hρ i)).trans_le hMle
  have hM₀ : 0 < M := by exact_mod_cast hMreal
  have hMhi : 1/(M:ℝ) ≤ ρ i :=
    (div_le_iff₀ hMreal).mpr (by simpa only [mul_comm] using (div_le_iff₀ (hρ i)).mp hMle)
  have hMρ : (M:ℝ)*ρ i ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (one_div_nonneg.mpr (hρ i).le)).le (hρ i).le
    rw [add_mul,div_mul_cancel₀ _ (hρ i).ne',one_mul] at h
    linarith only [h,hOne]
  have hMlo : ρ i/2 ≤ 1/(M:ℝ) := (le_div_iff₀ hMreal).mpr (by nlinarith only [hMρ])
  letI : Fact (0 < (1:ℝ)/ρ i) := ⟨one_div_pos.mpr (hρ i)⟩
  letI : Fact (0 < (1:ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
  have h := hTail hM₀ φ W (hB i) (hε i) (hr i) (hρ i) hρr hHalf hπ hTime hMlo hMhi
    strength (C i) (q i) hg.2.2.2 hG (ψ i) hH hn₀ hτ hψ
  have hRel : ρ i/r i = (L i)^(-20:ℝ) := mul_div_cancel_right₀ _ (hr i).ne'
  have hReal : (μ i).real {ω | e (L i) < |Z i ω|} ≤ Real.exp (-(J*L i)) := by
    simpa only [hRel,e,n₀,τ] using h.trans hExp
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hReal

end FixedMass
