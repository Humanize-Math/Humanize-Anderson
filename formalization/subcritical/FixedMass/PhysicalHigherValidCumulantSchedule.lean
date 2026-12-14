import FixedMass.PhysicalHigherValidCumulantInterval
import FixedMass.PhysicalOrdinaryValidJumpAtOutput
import FixedMass.PhysicalOrdinaryScheduleCumulant

/-! Accumulate the higher ordinary hierarchy along actual Gaussian--Poisson
screening prefixes. Every term is smoothed at the same output scale. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalValidHigherScheduleUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalHigherOrdinaryValidSchedule_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1/4) (hA : 0 ≤ A)
    (hB : 16 ≤ B) (hc : 0 < c) (hM : 0 ≤ M) {k : ℕ} (hk : 3 ≤ k)
    (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (N : ℕ) :
    ∃ C D L₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r₀ ε Bclamp L g : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → 0 ≤ g → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ)
      (ht : Monotone t) {T : ℝ}, t n ≤ T →
      let r (s : ℝ) := Real.exp s*r₀
      let hR (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let hHeat (s : ℝ) := mul_pos hα (sq_pos_of_pos (hR s))
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U' (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let after (j : ℕ) := physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (hHeat T) U L (Q j) k (t j)
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (physicalScreeningProductLaw P L (Q j))
        (hHeat s) (ordinaryEffectivePath hm r₀ (U' j).operator s) (r s) 8
      let S (j : ℕ) := Q (j+1) (Fin.last j)
      r T ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (S j).radius = r (t (j+1))) →
      (∀ j < n, (r (t (j+1)))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hR (t j)) (3*δ) ((U' j).operator ω)) →
      (∀ j < n, 2*Real.pi*(S j).radius ≤ 1 ∧ 4*(α*(S j).radius^2) ≤ 1 ∧
        (S j).width = B*(S j).radius ∧ (S j).width ≤ 8 ∧ 0 < (S j).delta ∧
        screeningScheduleInputReach (Q (j+1)) + ε*φ.radius ≤ A*(S j).radius) →
      (∀ j < n, (physicalScreeningProductLaw P L (Q j))
        {p | screeningEnergy m hm (S j) (physicalScreeningOnProduct m hm U (Q j)) p 0 < 5*(S j).delta} ≤ ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ j < n, ∀ s ∈ Ioc (t j) (t (j+1)), ∀ l, 1 ≤ l → l ≤ k+1 →
        q j s l ≤ ENNReal.ofReal (M*g^l)) →
      aritySpatialScale (r T) k * endpointAnchoredNorm (r T) 8 (after n) ≤
        aritySpatialScale (r T) k * endpointAnchoredNorm (r T) 8 (after 0) +
          ENNReal.ofReal (C*g^(k+1)/(2*(k : ℝ)-4)) + (n : ℝ≥0∞)*ENNReal.ofReal (D*L⁻¹^N) := by
  obtain ⟨C,hC,hFlow⟩ := exists_physicalValidHigherOrdinaryInterval_bound hα hα₁ hk e hM
  have hk₂ : 2 ≤ k := by omega
  obtain ⟨D,L₀,hD,hL₀,hJump⟩ := exists_physicalOrdinaryValidJumpAtOutput_le (P := P)
    hm hδ hα hA hB hc hk₂ e N
  refine ⟨C,D,L₀,hC,hD,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L g hr₀ hε hBclamp hL hg strength counterterm n Q t ht T htT
    r hR hHeat U U' after q S hRT hPrefix hRadius hRatio hPost hGeom hRare hCrude
  let before (j : ℕ) := physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (hHeat T) U L (Q j) k (t (j+1))
  have hMon : Monotone r := fun _ _ hst ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hst) hr₀.le
  have hRate : 0 < 2*(k : ℝ)-4 := by
    have hh : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine normalizedEndpointProfiles_highOrder_bound (r T) 8 k n before after t ht htT hRate
    (mul_nonneg hC (pow_nonneg hg _)) (ENNReal.ofReal (D*L⁻¹^N)) ?_ ?_ ?_
  · intro j hj
    exact measurable_physicalOrdinaryScheduleCumulant P hm hr₀ (hHeat T) U L (Q j) k _
  · intro j hj
    have hjT : t (j+1) ≤ T := (ht hj).trans htT
    have hh := @hFlow Ω _ P _ φ W m r₀ δ ε Bclamp hm hr₀ hδ hε hBclamp strength counterterm L j (Q j)
      (t j) (t (j+1)) T g (ht (Nat.le_succ j)) hjT hg hRT (hRatio j hj) (hPost j hj.le) (hCrude j hj)
    have hGood (s : ℝ) :
        physicalHeatCumulant (physicalScreeningProductLaw P L (Q j)) (hHeat T)
          (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀ (U' j).operator s) =
        physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (hHeat T) U L (Q j) k s :=
      physicalHeatCumulant_validEffectivePath (I := Fin k) P L (Q j) (r₀ := r₀) hm (hHeat T) U s
    change aritySpatialScale (r T) k*endpointAnchoredNorm (r T) 8
      (physicalHeatCumulant (physicalScreeningProductLaw P L (Q j)) (hHeat T)
        (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀ (U' j).operator (t (j+1)))) ≤
      aritySpatialScale (r T) k*endpointAnchoredNorm (r T) 8
        (physicalHeatCumulant (physicalScreeningProductLaw P L (Q j)) (hHeat T)
          (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀ (U' j).operator (t j))) + _ at hh
    rw [hGood,hGood] at hh
    exact hh
  · intro j hj
    obtain ⟨hπ,hTime,hWidth,hSmall,hΔ,hReach⟩ := hGeom j hj
    have hjT : t (j+1) ≤ T := (ht hj).trans htT
    have hSR : (S j).radius ≤ r T := (hRadius j hj).le.trans (hMon hjT)
    have hPre (ω : Ω × (Fin j → UnitTorusCandidate)) :
        physicalScreeningGapAt m hm (hR (t (j+1))) δ ((U' j).operator ω) :=
      physicalScreeningGapAt_between hm (hR (t j)) (hR (t (j+1))) hδ (hMon (ht (Nat.le_succ j)))
        (hRatio j hj) _ (hPost j hj.le ω)
    have hpre' (ω : Ω × (Fin j → UnitTorusCandidate)) :
        physicalScreeningGapAt m hm (S j).radius_pos δ ((U' j).operator ω) := by
      have hh := hPre ω
      simpa only [hRadius j hj] using hh
    have hpost' (ω : Ω × (Fin (j+1) → UnitTorusCandidate)) :
        physicalScreeningGapAt m hm (S j).radius_pos δ ((U' (j+1)).operator ω) := by
      have hh := hPost (j+1) hj ω
      have hcoef : δ / (r (t (j+1)))^2 ≤ (3*δ)/(r (t (j+1)))^2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      have hsm : physicalScreeningGapAt m hm (hR (t (j+1))) δ ((U' (j+1)).operator ω) :=
        fun u ↦ (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans (hh u)
      simpa only [hRadius j hj] using hsm
    have hBefore : before j = physicalHeatCumulant (physicalScreeningProductLaw P L (Q j)) (hHeat T)
        (physicalScreenedCumulantOperatorSlots hm (S j).radius_pos (fun _ : Fin k ↦ false) (physicalScreeningOnProduct m hm U (Q j))) :=
      physicalOrdinaryScheduleCumulant_eq_radius P hm hr₀ (hHeat T) (S j).radius_pos U L (Q j) k
        (t (j+1)) (hRadius j hj).symm
    have hAfter : after (j+1) = physicalHeatCumulant (physicalScreeningProductLaw P L (Q (j+1))) (hHeat T)
        (physicalScreenedCumulantOperatorSlots hm (S j).radius_pos (fun _ : Fin k ↦ false) (physicalScreeningOnProduct m hm U (Q (j+1)))) :=
      physicalOrdinaryScheduleCumulant_eq_radius P hm hr₀ (hHeat T) (S j).radius_pos U L (Q (j+1)) k
        (t (j+1)) (hRadius j hj).symm
    have hRare' :
        (physicalScreeningProductLaw P L (Q (j+1) ∘ Fin.castSucc))
          {p | screeningEnergy m hm (S j) (physicalScreeningOnProduct m hm U (Q (j+1) ∘ Fin.castSucc)) p 0 <
            5*(S j).delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) := by
      rw [hPrefix j hj]
      exact hRare j hj
    have hPre' : ∀ ω, physicalScreeningGapAt m hm (S j).radius_pos δ
        ((physicalScreeningOnProduct m hm U (Q (j+1) ∘ Fin.castSucc)).operator (validScreeningSample ω)) := by
      rw [hPrefix j hj]
      intro ω
      have hh := hpre' ω
      change physicalScreeningGapAt m hm (S j).radius_pos δ ((physicalScreeningValidOnProduct hm U (Q j)).operator ω) at hh
      rwa [physicalScreeningValidOnProduct_operator] at hh
    have hPost' (ω : Ω × (Fin (j+1) → UnitTorusCandidate)) :
        physicalScreeningGapAt m hm (S j).radius_pos δ
          ((physicalScreeningOnProduct m hm U (Q (j+1))).operator (validScreeningSample ω)) := by
      have hh := hpost' ω
      change physicalScreeningGapAt m hm (S j).radius_pos δ ((physicalScreeningValidOnProduct hm U (Q (j+1))).operator ω) at hh
      rwa [physicalScreeningValidOnProduct_operator] at hh
    rw [hBefore,hAfter]
    have h := hJump φ W hBclamp hε (hR T) hL strength counterterm (Q (j+1))
      hSR (hSR.trans hRT) hπ hTime hWidth hSmall hΔ hReach hRare' hPre' hPost'
    simpa only [hPrefix j hj] using h.2.2.2

end FixedMass


