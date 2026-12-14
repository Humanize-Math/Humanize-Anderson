import FixedMass.PhysicalThirdDefectValidInterval
import FixedMass.PhysicalThirdDefectValidScheduleJump
import FixedMass.PhysicalArityProfileValidMarks
import FixedMass.CumulantRealClockPrefix

/-! Third defect on an actual finite Poisson screening prefix. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalThirdDefectPrefixFlowUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem exists_physicalThirdDefectPrefixFlow_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (N : ℕ) :
    ∃ C J L₀ : ℝ, 0 ≤ C ∧ 0 ≤ J ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (a : ℕ → ℝ) (ha : Monotone a)
      {T : ℝ}, a n ≤ T → ∀ (D : ℝ → ℝ),
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let hT := mul_pos hα (cutoffTime_pos hr₀ T)
      let h (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U' (j : ℕ) := physicalScreeningOnProduct m hm U (Q j)
      let Uv (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (Uv j).operator
      let S (j : ℕ) := Q (j+1) (Fin.last j)
      let F (j : ℕ) := physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm hT (U' j).operator
      let b (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) hT (V j s) 2
      let db (j : ℕ) (s : ℝ) := ∫ x : Fin 2 × Bool → UnitTorus,
        physicalFrozenCumulantGenerator (μ j) hm hr₀ hT (Uv j).operator x s
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (h s) (V j s) (r s) 8
      let Z (j : ℕ) (s : ℝ) := ENNReal.ofReal (ordinaryCumulantNorm 2 (r s)
        (removeCumulantDiagonal (α*cutoffTime r₀ s)
          (physicalRelativeCumulant (μ j) (h s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder)))
      let β (j : ℕ) := if j = n then T else a (j+1)
      r T ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (S j).radius = r (a (j+1))) →
      (∀ j ≤ n, (r (β j))^2 ≤ (1+δ/2)*(r (a j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (a j)) (3*δ) ((Uv j).operator ω)) →
      (∀ j < n, 2*Real.pi*(S j).radius ≤ 1 ∧ 4*(α*(S j).radius^2) ≤ 1 ∧
        (S j).width = B*(S j).radius ∧ (S j).width ≤ 8 ∧ 0 < (S j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ A*(S j).radius) →
      (∀ j < n, (μ j) {p | screeningEnergy m hm (S j) (U' j) p 0 < 5*(S j).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ j < n, ‖b j (a (j+1))‖+‖b (j+1) (a (j+1))‖ ≤ M) →
      IntervalIntegrable (fun s ↦ Real.exp (-2*(T-s))*D s) volume (a 0) T →
      (∀ j ≤ n, ∀ s ∈ Ioo (a j) (β j), 0 ≤ D s ∧ q j s 4+q j s 1*q j s 3+Z j s*(2*q j s 2+Z j s)+
        ENNReal.ofReal (m*cutoffTime r₀ s*‖b j s‖^2+2*‖b j s‖*‖db j s‖) ≤ ENNReal.ofReal (D s)) →
      ordinaryCumulantNorm 3 (r T) (F n T) ≤ ordinaryCumulantNorm 3 (r T) (F 0 (a 0)) +
        C*(∫ s in (a 0)..T,Real.exp (-2*(T-s))*D s)+(n : ℝ)*J*L⁻¹^N := by
  obtain ⟨C,hC,hFlow⟩ := exists_validThirdDefectInterval_le hα hα'
  obtain ⟨J,L₀,hJ,hL₀,hJump⟩ := exists_physicalThirdDefectPrefixJump_le (P := P)
    hm hδ hα hA hB hc hM N
  refine ⟨C,J,L₀,hC,hJ,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q a ha T hnT D
    r hr hT h U μ U' Uv V S F b db q Z β hRT hPrefix hRadius hRatio hPost hGeom hRare hMass hDI hD
  let d (s : ℝ) := C*(Real.exp (-2*(T-s))*D s)
  have hd : IntervalIntegrable d volume (a 0) T := hDI.const_mul _
  have hβ (j : ℕ) (hj : j ≤ n) : a j ≤ β j ∧ β j ≤ T := by
    by_cases h : j = n
    · subst j
      simpa only [β,if_pos rfl] using And.intro hnT (le_refl T)
    · exact ⟨by simpa only [β,if_neg h] using ha (Nat.le_succ j),
        by simpa only [β,if_neg h] using (ha (Nat.lt_of_le_of_ne hj h)).trans hnT⟩
  have hαT : α*cutoffTime r₀ T = α*(r T)^2 :=
    congrArg (α*·) (cutoffTime_eq_clockRadius_sq r₀ T)
  let hT' := mul_pos hα (sq_pos_of_pos (hr T))
  have hB (j : ℕ) (s : ℝ) : b j s =
      physicalArityFullMass (μ j) hT' (ordinaryEffectivePath hm r₀ (U' j).operator s) 2 := by
    dsimp only [b,V,Uv,μ,U']
    rw [physicalArityFullMass_validEffectivePath P L (Q j) hm hT U s]
    unfold physicalArityFullMass
    rw [physicalHeatCumulant_eq_of_time_eq _ hT hT' hαT]
  have hF (j : ℕ) (s : ℝ) : F j s =
      physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm hT' (U' j).operator s :=
    physicalThirdDefectAtHeat_eq_of_time_eq (μ j) hm hT hT' hαT (U' j).operator s
  have hFlow' (j : ℕ) (hj : j ≤ n) :
      ordinaryCumulantNorm 3 (r T) (F j (β j)) ≤ ordinaryCumulantNorm 3 (r T) (F j (a j))+
        ∫ s in (a j)..(β j),d s := by
    have hBounds : uIcc (a j) (β j) ⊆ uIcc (a 0) T := by
      rw [uIcc_of_le (hβ j hj).1,uIcc_of_le ((ha (Nat.zero_le n)).trans hnT)]
      exact Icc_subset_Icc (ha (Nat.zero_le j)) (hβ j hj).2
    have he : (fun s ↦ C*Real.exp (-2*(T-s))*D s) = d := funext fun _ ↦ mul_assoc _ _ _
    have hI : IntegrableOn (fun s ↦ C*Real.exp (-2*(T-s))*D s) (Ioc (a j) (β j)) :=
      he ▸ (hd.mono_set hBounds).1
    have hh := @hFlow Ω _ P _ φ W m r₀ ε Bclamp δ hm hr₀ hε hBclamp hδ strength counterterm L j (Q j)
      (a j) (β j) T (hβ j hj).1 (hβ j hj).2 D hRT (hRatio j hj) (hPost j hj) hI (hD j hj)
    have hEq (u : ℝ) : physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm hT (Uv j).operator u = F j u :=
      physicalThirdDefectAtHeat_validEffectivePath P L (Q j) hm hT U u
    change ordinaryCumulantNorm 3 (r T) (physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm hT
      (Uv j).operator (β j)) ≤ ordinaryCumulantNorm 3 (r T)
        (physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm hT (Uv j).operator (a j))+
        (∫ s in Ioc (a j) (β j),C*Real.exp (-2*(T-s))*D s) at hh
    rw [hEq,hEq,he] at hh
    rw [intervalIntegral.integral_of_le (hβ j hj).1]
    exact hh
  have hStep {j : ℕ} (hj : j < n) : β j = a (j+1) := if_neg hj.ne
  have hJump' (j : ℕ) (hj : j < n) :
      Integrable (F j (a (j+1))) ∧ Integrable (F (j+1) (a (j+1))) ∧ ordinaryCumulantNorm 3 (r T)
        (fun z ↦ F (j+1) (a (j+1)) z-F j (a (j+1)) z) ≤ J*L⁻¹^N := by
    have hb' := hMass j hj
    rw [hB,hB] at hb'
    have hh := hJump φ W hr₀ hε hBclamp hL strength counterterm j Q a (ha (Nat.le_succ j))
      ((ha hj).trans hnT) hRT (hPrefix j hj) (hRadius j hj) (hStep hj ▸ hRatio j hj.le)
      (hPost j hj.le) (hPost (j+1) hj) (hGeom j hj) (hRare j hj) hb'
    rw [hF,hF]
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  have hLast : β n = T := if_pos rfl
  have hh := scaledCumulantClockPrefix_le (hr T) (4-2*(3:ℤ)) a ha hnT d (fun _ ↦ J*L⁻¹^N)
    (fun j ↦ F j (a (j+1))) (fun j ↦ F j (a j)) (F n T) hd
    (fun j hj ↦ ⟨(hJump' j hj).1,(hJump' j hj).2.1⟩)
    (fun j hj ↦ by simpa only [hStep hj] using hFlow' j hj.le)
    (fun j hj ↦ (hJump' j hj).2.2) (hLast ▸ hFlow' n le_rfl)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,d,intervalIntegral.integral_const_mul] at hh
  change ordinaryCumulantNorm 3 (r T) (F n T) ≤ ordinaryCumulantNorm 3 (r T) (F 0 (a 0)) +
    C*(∫ s in (a 0)..T,Real.exp (-2*(T-s))*D s)+(n : ℝ)*(J*L⁻¹^N) at hh
  exact hh.trans_eq (by ring)

end FixedMass
