import FixedMass.PhysicalHigherValidPrefixFlow

/-! The improved order of each higher arity at every point of each
actual clock interval. A common logarithmic factor in the crude
bounds is absorbed into the coupling used for the hierarchy estimate. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalHigherClockPowerBoundUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem exists_physicalHigherOrdinaryClock_power_bound {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1 / 4) (hA : 0 ≤ A)
    (hB : 16 ≤ B) (hc : 0 < c) {k : ℕ} (hk : 3 ≤ k)
    (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (N : ℕ) :
    ∃ C D L₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L g Λ I : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → 0 ≤ g → 1 ≤ Λ → 0 ≤ I → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : Monotone t) {S : ℝ}, t n ≤ S →
      let r (s : ℝ) := Real.exp s*r₀
      let hR (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let hHeat (s : ℝ) := mul_pos hα (sq_pos_of_pos (hR s))
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U' (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let F (T : ℝ) := physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (hHeat T) U L (Q 0) k (t 0)
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (physicalScreeningProductLaw P L (Q j))
        (hHeat s) (ordinaryEffectivePath hm r₀ (U' j).operator s) (r s) 8
      let last (j : ℕ) := Q (j+1) (Fin.last j)
      let b (j : ℕ) := if j=n then S else t (j+1)
      r S ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (last j).radius = r (t (j+1))) →
      (∀ j ≤ n, (r (b j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hR (t j)) (3*δ) ((U' j).operator ω)) →
      (∀ j < n, 2*Real.pi*(last j).radius ≤ 1 ∧ 4*(α*(last j).radius^2) ≤ 1 ∧
        (last j).width = B*(last j).radius ∧ (last j).width ≤ 8 ∧ 0 < (last j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ A*(last j).radius) →
      (∀ j < n, (physicalScreeningProductLaw P L (Q j))
        {p | screeningEnergy m hm (last j) (physicalScreeningOnProduct m hm U (Q j)) p 0 < 5*(last j).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ j ≤ n, ∀ s ∈ Ioc (t j) (b j), ∀ l, 1 ≤ l → l ≤ k+1 → q j s l ≤ ENNReal.ofReal (Λ*g^l)) →
      (∀ T ∈ Icc (t 0) S, aritySpatialScale (r T) k*endpointAnchoredNorm (r T) 8 (F T) ≤
        ENNReal.ofReal (I*(Λ*g)^(k+1))) →
      ∀ j ≤ n, ∀ T ∈ Icc (t j) (b j), q j T k ≤
        ENNReal.ofReal ((I+C)*(Λ*g)^(k+1)+(n : ℝ)*D*L⁻¹^N) := by
  obtain ⟨C,D,L₀,hC,hD,hL₀,hFlow⟩ := exists_physicalHigherOrdinaryValidPrefix_bound (P := P)
    hm hδ hα hα₁ hA hB hc (show (0:ℝ) ≤ 1 by norm_num) hk e N
  refine ⟨C,D,L₀,hC,hD,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L g Λ I hr₀ hε hBclamp hL hg hΛ hI strength counterterm n Q t ht S hnS
    r hR hHeat U U' F q last b hRS hPre hRadius hRatio hPost hGeom hRare hCrude hInit j hj T hT
  have hrM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hTS : T ≤ S := hT.2.trans (by
    by_cases h : j=n
    · simp only [b,if_pos h,le_refl]
    · exact (if_neg h).le.trans ((ht (lt_of_le_of_ne hj h)).trans hnS))
  have hTL : t 0 ≤ T := (ht (Nat.zero_le j)).trans hT.1
  let b' (l : ℕ) := if l=j then T else t (l+1)
  have hb (l : ℕ) (hl : l ≤ j) : b' l ≤ b l := by
    by_cases h : l=j
    · subst l
      exact (if_pos rfl).le.trans hT.2
    · have hNe : l ≠ n := ne_of_lt ((lt_of_le_of_ne hl h).trans_le hj)
      simp only [b',b,if_neg h,if_neg hNe,le_refl]
  have hR' (l : ℕ) (hl : l ≤ j) : (r (b' l))^2 ≤ (1+δ/2)*(r (t l))^2 :=
    (pow_le_pow_left₀ (hR _).le (hrM (hb l hl)) _).trans (hRatio l (hl.trans hj))
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  let g' := Λ*g
  have hg' : 0 ≤ g' := mul_nonneg hΛ₀ hg
  have hQ (l : ℕ) (hl : l ≤ j) (s : ℝ) (hs : s ∈ Ioc (t l) (b' l)) (i : ℕ) (hi₁ : 1 ≤ i) (hi₂ : i ≤ k+1) :
      q l s i ≤ ENNReal.ofReal (1*g'^i) := by
    have h := hCrude l (hl.trans hj) s ⟨hs.1,hs.2.trans (hb l hl)⟩ i hi₁ hi₂
    apply h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [one_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((pow_one Λ).symm.le.trans (pow_le_pow_right₀ hΛ hi₁)) (pow_nonneg hg _)
  have hh := hFlow φ W hr₀ hε hBclamp hL hg' strength counterterm j Q t ht hT.1 ((hrM hTS).trans hRS)
    (fun l hl ↦ hPre l (hl.trans_le hj)) (fun l hl ↦ hRadius l (hl.trans_le hj)) hR'
    (fun l hl ↦ hPost l (hl.trans hj)) (fun l hl ↦ hGeom l (hl.trans_le hj))
    (fun l hl ↦ hRare l (hl.trans_le hj)) hQ
  have hRaw : physicalHeatCumulant (physicalScreeningProductLaw P L (Q j)) (hHeat T)
      (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀ (U' j).operator T) =
      physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (hHeat T) U L (Q j) k T :=
    physicalHeatCumulant_validEffectivePath (I := Fin k) P L (Q j) (r₀ := r₀) hm (hHeat T) U T
  change aritySpatialScale (r T) k*endpointAnchoredNorm (r T) 8
    (physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (hHeat T) U L (Q j) k T) ≤
      aritySpatialScale (r T) k*endpointAnchoredNorm (r T) 8 (F T) +
        ENNReal.ofReal (C*g'^(k+1)/(2*(k : ℝ)-4))+(j : ℝ≥0∞)*ENNReal.ofReal (D*L⁻¹^N) at hh
  rw [← hRaw] at hh
  have hK : 1 ≤ 2*(k : ℝ)-4 := by
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hCJ : 0 ≤ C*g'^(k+1) := mul_nonneg hC (pow_nonneg hg' _)
  have hJump : 0 ≤ D*L⁻¹^N := mul_nonneg hD
    (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₀.trans hL))) _)
  refine hh.trans ((add_le_add (add_le_add (hInit T ⟨hTL,hTS⟩) (ENNReal.ofReal_le_ofReal
    (div_le_self hCJ hK))) (mul_le_mul_right' (Nat.cast_le.mpr hj) _)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hI (pow_nonneg hg' _)) hCJ,← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hI (pow_nonneg hg' _)) hCJ)
      (mul_nonneg (Nat.cast_nonneg _) hJump)]
  congr 1
  ring

end FixedMass
