import FixedMass.PhysicalOrdinaryCovarianceBandWithJumps
import FixedMass.PhysicalOrdinaryCovarianceFromCrude
import FixedMass.PhysicalOrdinaryCovarianceEnvelope
import FixedMass.PhysicalArityClockFixedHeat
import FixedMass.PhysicalCoupledGeometricRateScalars
import FixedMass.ScreeningClockTruncation

/-! The covariance bootstrap is closed by applying the quantitative
hierarchy estimates on the actual prefix ending at the first possible exit. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval Topology

noncomputable section
namespace FixedMass

local instance physicalOrdinaryCovarianceClosedUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6500000 in
theorem exists_eventually_physicalOrdinaryCovariance_closed
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α G B c rate strength A Bmass I₃ I₄ Ierr Alog Count : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hG : 0 ≤ G)
    (hB : 16 ≤ B) (hc : 0 < c) (hRate : 0 < rate) (hStrength : 0 < strength)
    (hCrit : strength < lambdaCritical) (hA : 0 ≤ A) (hBmass : (discriminant strength)⁻¹ < Bmass)
    (hI₃ : 0 ≤ I₃) (hI₄ : 0 ≤ I₄) (hIerr : 0 ≤ Ierr) (hAlog : 1 ≤ Alog) (hCount : 0 ≤ Count)
    (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let L := logCutoff ε
      let g₀ := coupling strength ε
      let Λ := Alog*(1+Real.log L)^p
      let R := terminalPhysicalRadius ε
      let M := Bmass*g₀^2
      let d := ((Bmass-(discriminant strength)⁻¹)/3)*g₀^2
      let E := C*covarianceClockErrorRate strength (10*p) L R
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      (hε : 0 < ε) {Bclamp : ℝ} (hBclamp : 0 ≤ Bclamp) (counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : StrictMono t) (h₀ : t 0 = 0)
      {S : ℝ}, t n ≤ S → S ≤ terminalPhysicalClock c ε → (n : ℝ) ≤ Count*L →
      ∀ {Dinit : ℝ}, 0 ≤ Dinit → Dinit ≤ Λ*g₀^2 →
      let hr₀ := mul_pos hc hε
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U' (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U' j).operator
      let F (k : ℕ) (T : ℝ) := physicalOrdinaryScheduleCumulant (r₀ := r₀)
        P hm (mul_pos hα (sq_pos_of_pos (hr T))) U L (Q 0) k (t 0)
      let F₁ (T : ℝ) (z : Fin 1 → UnitTorus) := physicalOrdinaryScheduleCumulant (r₀ := r₀)
        P hm (mul_pos hα (sq_pos_of_pos (hr T))) U L (Q 0) 1 0 (Fin.cons 0 z ∘ physicalMeanEndpointOrder)
      let F₂ (T : ℝ) (z : Fin 3 → UnitTorus) := physicalOrdinaryScheduleCumulant (r₀ := r₀)
        P hm (mul_pos hα (sq_pos_of_pos (hr T))) U L (Q 0) 2 0 (Fin.cons 0 z ∘ coarseCovarianceOrder)
      let a (j : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ j) (ht₀ s) (V j s) 1‖
      let raw (j : ℕ) := physicalScreeningOnProduct m hm U (Q j)
      let hθ := mul_pos hα (sq_pos_of_pos (hr S))
      let b₀ (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) hθ (ordinaryEffectivePath hm r₀ (raw j).operator s) 2
      let F₃ (T : ℝ) (j : ℕ) := physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm (ht₀ T) (raw j).operator
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (ht₀ s) (V j s) (r s) 8
      let b (j : ℕ) := if j=n then S else t (j+1)
      let Qlast (j : ℕ) := Q (j+1) (Fin.last j)
      (r S)^2 ≤ 1/2 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (Qlast j).radius = r (t (j+1))) →
      (∀ j ≤ n, (r (b j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((U' j).operator ω)) →
      (∀ j < n, 2*Real.pi*(Qlast j).radius ≤ 1 ∧ 4*(α*(Qlast j).radius^2) ≤ 1 ∧
        (Qlast j).width = B*(Qlast j).radius ∧ (Qlast j).width ≤ 8 ∧ 0 < (Qlast j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ G*(Qlast j).radius) →
      (∀ j < n, (μ j) {p | screeningEnergy m hm (Qlast j) (physicalScreeningOnProduct m hm U (Q j)) p 0 <
        5*(Qlast j).delta} ≤ ENNReal.ofReal (Real.exp (-(rate*L)))) →

      (∀ j ≤ n, ∀ u ∈ Icc (t j) (b j), a j u ≤ A*g₀^2) →
      (∀ j ≤ n, ∀ u ∈ Icc (t j) (b j), ∀ k, 1 ≤ k → k ≤ 5 → q j u k ≤ ENNReal.ofReal (Λ*g₀^k)) →
      (∀ T ∈ Icc 0 S, let R := r T
        aritySpatialScale R 3*endpointAnchoredNorm R 8 (F 3 T) ≤ ENNReal.ofReal (I₃*(Λ*g₀)^4) ∧
        aritySpatialScale R 4*endpointAnchoredNorm R 8 (F 4 T) ≤ ENNReal.ofReal (I₄*(Λ*g₀)^5)) →
      (∀ T ∈ Icc 0 S, ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₁ T)) ≤ Λ*g₀^2 ∧
        ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₂ T)) ≤ Dinit*Real.exp (-2*T)) →
      (∀ T ∈ Icc 0 S, ordinaryCumulantNorm 3 (r T) (F₃ T 0 0) ≤ Ierr*Λ*g₀^4*Real.exp (-2*T)) →
      ‖b₀ 0 0-(covarianceClockReference strength L 0 : ℂ)‖ ≤ Ierr*Λ*g₀^3 →
      ∀ j ≤ n, ∀ T ∈ Icc (t j) (b j), ‖b₀ j T‖ < M-d ∧
        ‖b₀ j T-(covarianceClockReference strength L T : ℂ)‖ ≤ E*Real.exp ((2*rgCoefficient*M)*T) := by
  have hDisc := discriminant_pos hStrength hCrit
  have hBmass₀ : 0 ≤ Bmass := (inv_nonneg.mpr hDisc.le).trans hBmass.le
  obtain ⟨D,K,J,L₀,hD,hK,hJ,hL₀,hHierarchy⟩ := exists_physicalOrdinaryCovariance_from_crude
    (P := P) hm hδ hα hα' hG hB hRate hA hBmass₀ (sq_nonneg strength) hIerr hI₃ hI₄ e₃ e₄
  let C := (D+Ierr+1)*(K*Alog^5)^2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  have hCg := (coupling_tendsto_real_cutoff_zero strength).eventually_le_const zero_lt_one
  filter_upwards [tendsto_logCutoff_atTop.eventually_ge_atTop (max L₀ Count),
    eventually_physicalOrdinaryCovariance_envelope_small strength Alog K p,
    eventually_physicalOrdinary_jump_budget hStrength hCount (zero_le_one.trans hJ),
    eventually_terminalPhysicalClock_mem hc, hCg,
    eventually_physicalOrdinaryCovariance_band_with_jumps (P := P) hm hδ hα hα' hG
      hB (c := c) hc hRate hStrength hCrit hBmass hC (10*p)] with ε hL hSmall hDrop hSmax hg₁ hClose
  intro r₀ L g₀ Λ R M d E φ W hε Bclamp hBclamp counterterm n Q t ht h₀
    S hS hSfinal hN Dinit hDinit hDini hr₀ r hr ht₀ U μ U' V F F₁ F₂ a raw hθ
    b₀ F₃ q b Qlast hR hPrefix hRadius hRatio hPost hGeom hRare hMean hCrude hInitHigh hInit hIerr₀ hInitB
  let m₂ (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) (ht₀ s) (V j s) 2
  have hL₁ : 1 ≤ L := hL₀.trans ((le_max_left _ _).trans hL)
  have hLpos : 0 < L := zero_lt_one.trans_le hL₁
  have hg : 0 ≤ g₀ := div_nonneg hStrength.le (Real.sqrt_nonneg _)
  have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hAlog (one_le_pow₀ (by
    linarith only [Real.log_nonneg hL₁] : 1 ≤ 1+Real.log L))
  have hg2 : g₀^2 = strength^2/L := coupling_sq_eq_of_logCutoff_nonneg hLpos.le
  have hLg : L*g₀^2 = strength^2 := by rw [hg2]; field_simp
  have hM : (strength^2/L)/discriminant strength ≤ M := by
    rw [← hg2,div_eq_mul_inv,mul_comm (g₀^2)]
    exact mul_le_mul_of_nonneg_right hBmass.le (sq_nonneg _)
  have hrM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hRS : r S ≤ R := (hrM hSfinal).trans_eq (terminalPhysicalClock_radius_eq hc hε)
  have hS0 : 0 ≤ S := h₀ ▸ (ht.monotone (Nat.zero_le n)).trans hS
  have hErrEnvelope {T : ℝ} (hT : T ≤ S) :
      D*((K*Λ^5)^2*(L*g₀^5+g₀^4+g₀^3)+L*g₀^4*(r T)^2+L^(-3:ℝ)) ≤ E ∧
        Ierr*Λ*g₀^3 ≤ E := by
    have hh := physicalOrdinaryCovariance_envelope p hStrength.le hL₁ (hr T).le
      ((hrM hT).trans hRS) hAlog hK hD hIerr
    rwa [← coupling_eq_logCutoff_rpow hLpos.le] at hh
  have hApprox (j : ℕ) (hj : j ≤ n)
      (hprev : ∀ i < j, ∀ s ∈ Icc (t i) (b i), ‖b₀ i s‖ ≤ M)
      (T : ℝ) (hT : T ∈ Icc (t j) (b j))
      (hcurr : ∀ s ∈ Icc (t j) T, ‖b₀ j s‖ ≤ M) :
      ‖b₀ j T-(covarianceClockReference strength L T : ℂ)‖ ≤ E*Real.exp ((2*rgCoefficient*M)*T) := by
    obtain ⟨hTS,hEnd,hIndex⟩ := screeningClock_truncate ht.monotone hj hS hT
    have hT₀ : 0 ≤ T := h₀ ▸ (ht.monotone (Nat.zero_le j)).trans hT.1
    let b' (i : ℕ) := if i=j then T else t (i+1)
    let θ' := mul_pos hα (sq_pos_of_pos (hr T))
    let fixed (i : ℕ) (s : ℝ) := physicalArityFullMass (μ i) θ' (ordinaryEffectivePath hm r₀ (raw i).operator s) 2
    have hSubset (i : ℕ) (hi : i ≤ j) : Icc (t i) (b' i) ⊆ Icc (t i) (b i) :=
      Icc_subset_Icc_right (hEnd i hi)
    have hMass (i : ℕ) (hi : i ≤ j) (s : ℝ) (hs : s ∈ Icc (t i) (b i)) :
        m₂ i s = fixed i s ∧ m₂ i s = b₀ i s := by
      exact ⟨(physicalArityFullMass_clock_eq_fixedHeat (P := P) hm hr₀ hα hδ θ' U L (Q i)
        (hRatio i (hi.trans hj)) (hPost i (hi.trans hj)) s hs).2,
        (physicalArityFullMass_clock_eq_fixedHeat (P := P) hm hr₀ hα hδ hθ U L (Q i)
        (hRatio i (hi.trans hj)) (hPost i (hi.trans hj)) s hs).2⟩
    have hBand (i : ℕ) (hi : i ≤ j) (s : ℝ) (hs : s ∈ Icc (t i) (b' i)) :
        a i s ≤ A*g₀^2 ∧ ‖m₂ i s‖ ≤ M := by
      have hs' := hSubset i hi hs
      refine ⟨hMean i (hi.trans hj) s hs',?_⟩
      rw [(hMass i hi s hs').2]
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact hprev i hlt s hs'
      · exact hcurr s ⟨hs.1,by simpa only [b',if_pos rfl] using hs.2⟩
    have hZero : (0:ℝ) ∈ Icc (t 0) (b' 0) := by
      refine ⟨h₀.le,?_⟩
      by_cases hjz : 0=j
      · simp only [b',if_pos hjz]
        exact hT₀
      · simp only [b',if_neg hjz]
        exact h₀ ▸ ht.monotone (Nat.zero_le (0+1))
    have hFix (i : ℕ) (hi : i ≤ j) (s : ℝ) (hs : s ∈ Icc (t i) (b' i)) : fixed i s = b₀ i s :=
      (hMass i hi s (hSubset i hi hs)).1.symm.trans (hMass i hi s (hSubset i hi hs)).2
    have hDrop₁ := (hDrop j ((Nat.cast_le.mpr hj).trans hN)).1
    have hDrop₀ : (j:ℝ)*L⁻¹^6 ≤ L^(-3:ℝ) := by
      have hInv : 0 ≤ L⁻¹ := inv_nonneg.mpr hLpos.le
      have hInv₁ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL₁
      have hNL : (j:ℝ) ≤ L*L := ((Nat.cast_le.mpr hj).trans hN).trans
        (mul_le_mul_of_nonneg_right ((le_max_right L₀ Count).trans hL) hLpos.le)
      have hh := mul_le_mul_of_nonneg_right hNL (pow_nonneg hInv 6)
      have hEq : L*L*L⁻¹^6 = L⁻¹^4 := by field_simp [hLpos.ne']; ring
      rw [hEq] at hh
      have hRpow : L^(-3:ℝ) = L⁻¹^3 := by
        rw [show (-3:ℝ) = -(3:ℕ) by norm_num,Real.rpow_neg hLpos.le,Real.rpow_natCast,inv_pow]
      rw [hRpow]
      exact hh.trans (pow_le_pow_of_le_one hInv hInv₁ (by decide : (3:ℕ) ≤ 4))
    have hRatio' (i : ℕ) (hi : i ≤ j) : (r (b' i))^2 ≤ (1+δ/2)*(r (t i))^2 :=
      (pow_le_pow_left₀ (hr _).le (hrM (hEnd i hi)) 2).trans (hRatio i (hi.trans hj))
    have hHalf : (r T)^2 ≤ 1/2 := (pow_le_pow_left₀ (hr _).le (hrM hTS) 2).trans hR
    have hResult := @hHierarchy φ W r₀ ε Bclamp L hr₀ hε hBclamp ((le_max_left _ _).trans hL)
      strength counterterm hStrength hCrit j Q t ht h₀ T hT.1 (hTS.trans (hSfinal.trans hSmax.2))
      g₀ Λ Dinit hg hg₁ hΛ hDinit hDini
      ((mul_le_mul_of_nonneg_right (hTS.trans (hSfinal.trans hSmax.2)) (sq_nonneg g₀)).trans_eq hLg)
      hSmall hDrop₁ hDrop₀ hM hHalf (fun i hi ↦ hPrefix i (hi.trans_le hj))
      (fun i hi ↦ hRadius i (hi.trans_le hj)) hRatio'
      (fun i hi ↦ hPost i (hi.trans hj)) (fun i hi ↦ hGeom i (hi.trans_le hj))
      (fun i hi ↦ hRare i (hi.trans_le hj)) hBand
      (fun i hi s hs ↦ hCrude i (hi.trans hj) s (hSubset i hi hs))
      (fun s hs ↦ hInitHigh s ⟨hs.1,hs.2.trans hTS⟩) (fun s hs ↦ hInit s ⟨hs.1,hs.2.trans hTS⟩)
      (fun s hs ↦ hIerr₀ s ⟨hs.1,hs.2.trans hTS⟩) (by
        change ‖fixed 0 0-(covarianceClockReference strength L 0 : ℂ)‖ ≤ Ierr*Λ*g₀^3
        rwa [hFix 0 (Nat.zero_le j) 0 hZero])
      T ⟨hT₀,le_rfl⟩
    change ‖fixed (screeningClockPrefixIndex t j T) T-(covarianceClockReference strength L T : ℂ)‖ ≤ _ at hResult
    rw [hIndex,hFix j le_rfl T ⟨hT.1,(if_pos rfl).ge⟩] at hResult
    exact hResult.trans (mul_le_mul_of_nonneg_right (hErrEnvelope hTS).1 (Real.exp_pos _).le)
  have hStrict := hClose φ W hε hBclamp counterterm n Q t ht.monotone h₀ hS hSfinal
    hR hPrefix hRadius hRatio hPost hGeom hRare (hInitB.trans (hErrEnvelope le_rfl).2) hApprox
  have hd : 0 ≤ d := mul_nonneg (div_nonneg (sub_nonneg.mpr hBmass.le) (by norm_num)) (sq_nonneg _)
  intro j hj T hT
  refine ⟨hStrict j hj T hT,hApprox j hj (fun i hi s hs ↦ ?_) T hT (fun s hs ↦ ?_)⟩
  · exact (hStrict i (hi.le.trans hj) s hs).le.trans (sub_le_self _ hd)
  · exact (hStrict j hj s ⟨hs.1,hs.2.trans hT.2⟩).le.trans (sub_le_self _ hd)

end FixedMass
