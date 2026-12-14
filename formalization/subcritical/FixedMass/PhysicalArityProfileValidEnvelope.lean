import FixedMass.PhysicalArityProfileValidCrude

/-! A common crude envelope for the finitely many ordinary arities
used by the physical continuation argument. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalArityProfileValidEnvelopeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalArityProfile_valid_clock_envelope {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A c strength : ℝ} {M k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hc : 0 < c)
    (hstrength : 0 < strength) (hk₀ : 1 ≤ k₀) :
    ∃ C L₀ : ℝ, 1 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r₀ L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr₀ : 0 < r₀) (s : ℝ),
      L₀ ≤ L → ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      let r := Real.exp s*r₀
      let hr := mul_pos (Real.exp_pos s) hr₀
      let μ := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let Uv := physicalScreeningValidOnProduct hm U q
      let V := ordinaryEffectivePath hm r₀ Uv.operator s
      let Vr := ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator s
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k₀
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      (∀ p, physicalScreeningGapAt m hm hr δ (Uv.operator p)) →
      (∀ x : UnitTorus, μ (physicalRoughKernelGood hT r z Vr x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c*L*z^2)))) →
      ∀ k, 1 ≤ k → k ≤ M →
      physicalArityProfile μ ht V r 8 k ≤
        ENNReal.ofReal (((C*(1+Real.log L)^(k₀+12))*(strength*L^(-1/2 : ℝ)))^k) := by
  let e (i : Fin M) : Fin (i.1+1) × Bool ≃ Fin ((2*(i.1+1)-1)+1) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega)
  have h (i : Fin M) := exists_physicalArityProfile_valid_clock_polylog_of_rough (P := P)
    hm hδ hα hA hc hstrength hk₀ (Nat.zero_lt_succ i.1) (e i)
  choose C L₀ hC hL₀ hCrude using h
  let C₁ := 1+∑ i : Fin M,C i
  let L₁ := 1+∑ i : Fin M,L₀ i
  have hC₁ : 1 ≤ C₁ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hC i)
  have hL₁ : 1 ≤ L₁ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hL₀ i))
  refine ⟨C₁,L₁,hC₁,hL₁,?_⟩
  intro n φ W Bclamp ε r₀ L hBclamp hε hr₀ s hL counterterm q r hr μ U Uv V Vr ht hT z
    hR hπ hTime hReach hGap hTail k hk hkM
  let i : Fin M := ⟨k-1,by omega⟩
  have hi : i.1.succ=k := by dsimp only [i]; omega
  have hCi : C i ≤ C₁ := (Finset.single_le_sum (fun j _ ↦ hC j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hLi : L₀ i ≤ L := ((Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hL₀ j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)).trans hL
  have h := hCrude i φ W hBclamp hε hr₀ s hLi counterterm q hR hπ hTime hReach hGap hTail
  rw [hi] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  let w := 1+Real.log L
  let g := strength*L^(-1/2 : ℝ)
  have hL' := hL₁.trans hL
  have hw : 1 ≤ w := by dsimp only [w]; linarith only [Real.log_nonneg hL']
  have hg : 0 ≤ g := mul_nonneg hstrength.le (Real.rpow_nonneg (zero_le_one.trans hL') _)
  have hPower : k*k₀+4*(2*k-1)+8 ≤ (k₀+12)*k := by
    rw [add_mul,mul_comm k₀ k]
    omega
  have hCpow : C i ≤ C₁^k := hCi.trans ((pow_one C₁).symm.le.trans (pow_le_pow_right₀ hC₁ hk))
  change C i*w^(k*k₀+4*(2*k-1)+8)*g^k ≤ (C₁*w^(k₀+12)*g)^k
  rw [mul_pow (C₁*w^(k₀+12)) g k,mul_pow C₁ (w^(k₀+12)) k,← pow_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hCpow (pow_le_pow_right₀ hw hPower) (pow_nonneg (zero_le_one.trans hw) _)
      (pow_nonneg (zero_le_one.trans hC₁) _)) (pow_nonneg hg _)

end FixedMass
