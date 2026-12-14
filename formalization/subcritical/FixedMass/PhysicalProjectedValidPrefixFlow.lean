import FixedMass.PhysicalProjectedScheduleValidJump
import FixedMass.PhysicalScreenedClockGap
import FixedMass.ProjectedCumulantPrefix
import FixedMass.PhysicalProjectedMeanValidInterval
import FixedMass.PhysicalProjectedCovarianceValidInterval

/-! Projected mean and covariance on an actual screening prefix,
including the last partial interval and the actual jump contributions. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalProjectedValidPrefixFlowUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem projectedValidPrefix_add_final {n : ℕ} (a : ℕ → ℝ) (ha : Monotone a) {T : ℝ}
    (hnT : a n ≤ T) (D : ℝ → ℝ) (hD : IntervalIntegrable D volume (a 0) T)
    {x₀ x y J : ℝ}
    (hx : x ≤ x₀+(∫ s in (a 0)..(a n),D s)+J)
    (hy : y ≤ x+(∫ s in (a n)..T,D s)) :
    y ≤ x₀+(∫ s in (a 0)..T,D s)+J := by
  have h₀ := ha (Nat.zero_le n)
  have hA := hD.mono (by
    rw [uIcc_of_le h₀, uIcc_of_le (h₀.trans hnT)]
    exact Icc_subset_Icc_right hnT) le_rfl
  have hB := hD.mono (by
    rw [uIcc_of_le hnT,uIcc_of_le (h₀.trans hnT)]
    exact Icc_subset_Icc_left h₀) le_rfl
  have hSum := intervalIntegral.integral_add_adjacent_intervals hA hB
  rw [← hSum]
  exact hy.trans ((add_le_add_right hx _).trans_eq (by ring))

set_option maxHeartbeats 3200000 in
theorem exists_physicalProjectedValidPrefixFlow_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α G B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4)
    (hG : 0 ≤ G) (hB : 16 ≤ B) (hc : 0 < c) (N : ℕ) :
    ∃ C₁ C₂ J₁ J₂ L₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ J₁ ∧ 0 ≤ J₂ ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : Monotone t)
      {T : ℝ}, t n ≤ T → ∀ (D₁ D₂ : ℝ → ℝ),
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let hT := mul_pos hα (sq_pos_of_pos (hr T))
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U' (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U' j).operator
      let S (j : ℕ) := Q (j+1) (Fin.last j)
      let F₁ (j : ℕ) (s : ℝ) (z : Fin 1 → UnitTorus) :=
        physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm hT U L (Q j) 1 s (Fin.cons 0 z ∘ physicalMeanEndpointOrder)
      let F₂ (j : ℕ) (s : ℝ) (z : Fin 3 → UnitTorus) :=
        physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm hT U L (Q j) 2 s (Fin.cons 0 z ∘ coarseCovarianceOrder)
      let Y (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₁ j s))
      let Z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₂ j s))
      let smallHeat (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let y (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (smallHeat s) (fun _ : Fin 1 ↦ V j s) physicalMeanEndpointOrder))
      let z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (smallHeat s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
      let a (j : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ j) (smallHeat s) (V j s) 1‖
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (smallHeat s) (V j s) (r s) 8
      let b (j : ℕ) := if j = n then T else t (j+1)
      r T ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (S j).radius = r (t (j+1))) →
      (∀ j ≤ n, (r (b j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((U' j).operator ω)) →
      (∀ j < n, 2*Real.pi*(S j).radius ≤ 1 ∧ 4*(α*(S j).radius^2) ≤ 1 ∧
        (S j).width = B*(S j).radius ∧ (S j).width ≤ 8 ∧ 0 < (S j).delta ∧
        screeningScheduleInputReach (Q (j+1)) + ε*φ.radius ≤ G*(S j).radius) →
      (∀ j < n, (μ j) {p | screeningEnergy m hm (S j) (physicalScreeningOnProduct m hm U (Q j)) p 0 < 5*(S j).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      IntervalIntegrable D₁ volume (t 0) T →
      IntervalIntegrable (fun s ↦ D₂ s*Real.exp (-2*(T-s))) volume (t 0) T →
      (∀ j ≤ n, ∀ s ∈ Ioo (t j) (b j),
        z j s+((a j s)^2+a j s*y j s+(r s/r T)^2*(y j s)^2) ≤ D₁ s) →
      (∀ j ≤ n, ∀ s ∈ Ioo (t j) (b j),
        0 ≤ D₂ s ∧ (∑ i : Fin 2, ordinaryHierarchySlotSource i (q j s)) ≤ ENNReal.ofReal (D₂ s)) →
      Y n T ≤ Y 0 (t 0)+C₁*(∫ s in (t 0)..T,D₁ s)+(n : ℝ)*J₁*L⁻¹^N ∧
      Z n T ≤ Z 0 (t 0)+C₂*(∫ s in (t 0)..T,D₂ s*Real.exp (-2*(T-s)))+(n : ℝ)*J₂*L⁻¹^N := by
  obtain ⟨C₁,hC₁,hMean⟩ := exists_validProjectedMeanInterval_le hα hα'
  obtain ⟨C₂,hC₂,hCov⟩ := exists_validProjectedCovarianceInterval_variable_le hα hα'
  obtain ⟨J₁,L₁,hJ₁,hL₁,hJump₁⟩ := exists_physicalProjectedValidPrefixJump_le (P := P)
    hm hδ hα hG hB hc (k := 1) (by decide) physicalMeanEndpointOrder N
  obtain ⟨J₂,L₂,hJ₂,hL₂,hJump₂⟩ := exists_physicalProjectedValidPrefixJump_le (P := P)
    hm hδ hα hG hB hc (k := 2) (by decide) coarseCovarianceOrder N
  refine ⟨C₁,C₂,J₁,J₂,max L₁ L₂,hC₁,hC₂,hJ₁,hJ₂,hL₁.trans (le_max_left _ _),?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q t ht T hnT D₁ D₂
    r hr hT U μ U' V S F₁ F₂ Y Z smallHeat y z a q b hRT hPrefix hRadius hRatio hPost hGeom hRare
    hDI₁ hDI₂ hD₁ hD₂
  have hL₁' : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL₂' : L₂ ≤ L := (le_max_right _ _).trans hL
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₁.trans hL₁'))) _
  have hb (j : ℕ) (hj : j ≤ n) : t j ≤ b j ∧ b j ≤ T := by
    by_cases h : j = n
    · subst j
      simpa only [b,if_pos rfl] using And.intro hnT (le_refl T)
    · exact ⟨by simpa only [b,if_neg h] using ht (Nat.le_succ j),
        by simpa only [b,if_neg h] using (ht (Nat.lt_of_le_of_ne hj h)).trans hnT⟩
  have hBounds (j : ℕ) (hj : j ≤ n) : Icc (t j) (b j) ⊆ Icc (t 0) T :=
    Icc_subset_Icc (ht (Nat.zero_le j)) (hb j hj).2
  have hStep {j : ℕ} (hj : j < n) : b j = t (j+1) := if_neg hj.ne
  have h₀T : t 0 ≤ T := (ht (Nat.zero_le n)).trans hnT
  have hInt {D : ℝ → ℝ} (hD : IntervalIntegrable D volume (t 0) T) (j : ℕ) (hj : j ≤ n) :
      IntervalIntegrable D volume (t j) (b j) :=
    hD.mono (by rw [uIcc_of_le (hb j hj).1,uIcc_of_le h₀T]; exact hBounds j hj) le_rfl
  let d₁ (s : ℝ) := C₁*D₁ s
  let d₂ (s : ℝ) := C₂*(D₂ s*Real.exp (-2*(T-s)))
  have hd₁ : IntervalIntegrable d₁ volume (t 0) T := hDI₁.const_mul _
  have hd₂ : IntervalIntegrable d₂ volume (t 0) T := hDI₂.const_mul _
  have hRel {k : ℕ} (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (j : ℕ) (s : ℝ) :
      physicalRelativeCumulant (μ j) hT (fun _ : Fin k ↦ V j s) e =
        fun z ↦ physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm hT U L (Q j) k s (Fin.cons 0 z ∘ e) := by
    funext z
    exact congrFun (physicalHeatCumulant_validEffectivePath (I := Fin k) P L (Q j)
      (r₀ := r₀) hm hT U s) (Fin.cons 0 z ∘ e)
  have hPost' (j : ℕ) (hj : j ≤ n) (ω : Ω × (Fin j → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm (hr (t j)) (3*δ)
        ((physicalScreeningOnProduct m hm U (Q j)).operator (validScreeningSample ω)) := by
    have hh := hPost j hj ω
    change physicalScreeningGapAt m hm (hr (t j)) (3*δ)
      ((physicalScreeningValidOnProduct hm U (Q j)).operator ω) at hh
    rwa [physicalScreeningValidOnProduct_operator] at hh
  have hFlow₁ (j : ℕ) (hj : j ≤ n) :
      Y j (b j) ≤ Y j (t j)+(∫ s in (t j)..(b j),d₁ s) := by
    have hgap := physicalScreenedClock_closedInterval_gap hm hr₀ hδ (U' j) (hRatio j hj) (hPost j hj)
    have h := @hMean Ω _ P _ φ W m r₀ ε Bclamp hm hr₀ hε hBclamp strength counterterm L j (Q j)
      (t j) (b j) T (δ/(r (b j))^2) (hb j hj).1 (hb j hj).2 (div_pos hδ (sq_pos_of_pos (hr (b j)))) D₁
      hRT hgap (hInt hDI₁ j hj).1 (hD₁ j hj)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (hb j hj).1]
    dsimp only [Y]
    have hF (u : ℝ) : physicalRelativeCumulant (μ j) hT (fun _ : Fin 1 ↦ V j u) physicalMeanEndpointOrder =
        F₁ j u := hRel physicalMeanEndpointOrder j u
    rw [← hF (b j),← hF (t j)]
    exact h
  have hFlow₂ (j : ℕ) (hj : j ≤ n) :
      Z j (b j) ≤ Z j (t j)+(∫ s in (t j)..(b j),d₂ s) := by
    have hgap := physicalScreenedClock_closedInterval_gap hm hr₀ hδ (U' j) (hRatio j hj) (hPost j hj)
    have he : (fun s ↦ C₂*D₂ s*Real.exp (-2*(T-s))) = d₂ := funext fun _ ↦ mul_assoc _ _ _
    have hI : IntegrableOn (fun s ↦ C₂*D₂ s*Real.exp (-2*(T-s))) (Ioc (t j) (b j)) :=
      he ▸ (hInt hd₂ j hj).1
    have h := @hCov Ω _ P _ φ W m r₀ ε Bclamp hm hr₀ hε hBclamp strength counterterm L j (Q j)
      (t j) (b j) T (δ/(r (b j))^2) (hb j hj).1 (hb j hj).2 (div_pos hδ (sq_pos_of_pos (hr (b j)))) D₂
      hRT hgap hI (hD₂ j hj)
    rw [intervalIntegral.integral_of_le (hb j hj).1,← he]
    dsimp only [Z]
    have hF (u : ℝ) : physicalRelativeCumulant (μ j) hT (fun _ : Fin 2 ↦ V j u) coarseCovarianceOrder =
        F₂ j u := hRel coarseCovarianceOrder j u
    rw [← hF (b j),← hF (t j)]
    exact h
  have hJump₁' (j : ℕ) (hj : j < n) := hJump₁ φ W hr₀ hε hBclamp hL₁' strength counterterm j Q t
    (ht (Nat.le_succ j)) ((ht hj).trans hnT) hRT (hPrefix j hj) (hRadius j hj)
    (hStep hj ▸ hRatio j hj.le) (hPost' j hj.le) (hPost' (j+1) hj) (hGeom j hj) (hRare j hj)
  have hJump₂' (j : ℕ) (hj : j < n) := hJump₂ φ W hr₀ hε hBclamp hL₂' strength counterterm j Q t
    (ht (Nat.le_succ j)) ((ht hj).trans hnT) hRT (hPrefix j hj) (hRadius j hj)
    (hStep hj ▸ hRatio j hj.le) (hPost' j hj.le) (hPost' (j+1) hj) (hGeom j hj) (hRare j hj)
  have hCut {D : ℝ → ℝ} (hD : IntervalIntegrable D volume (t 0) T) :
      IntervalIntegrable D volume (t 0) (t n) := hD.mono (by
        rw [uIcc_of_le (ht (Nat.zero_le n)),uIcc_of_le h₀T]
        exact Icc_subset_Icc_right hnT) le_rfl
  have hY := ordinaryProjectedCumulant_prefix_le (k := 1) (hr T) hT t ht d₁ (fun _ ↦ J₁*L⁻¹^N)
    (fun j ↦ F₁ j (t (j+1))) (fun j ↦ F₁ j (t j)) (hCut hd₁)
    (fun j hj ↦ ⟨(hJump₁' j hj).1,(hJump₁' j hj).2.1⟩)
    (fun j hj ↦ by simpa only [hStep hj] using hFlow₁ j hj.le)
    (fun j hj ↦ by simpa only [Nat.cast_one,mul_one,sub_self,zero_mul,Real.exp_zero] using (hJump₁' j hj).2.2)
  have hZ := ordinaryProjectedCumulant_prefix_le (k := 2) (hr T) hT t ht d₂ (fun _ ↦ J₂*L⁻¹^N)
    (fun j ↦ F₂ j (t (j+1))) (fun j ↦ F₂ j (t j)) (hCut hd₂)
    (fun j hj ↦ ⟨(hJump₂' j hj).1,(hJump₂' j hj).2.1⟩)
    (fun j hj ↦ by simpa only [hStep hj] using hFlow₂ j hj.le)
    (fun j hj ↦ by
      refine (hJump₂' j hj).2.2.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hJ₂ ?_) hLpow)
      apply Real.exp_le_one_iff.mpr
      have h := sub_nonneg.mpr ((ht hj).trans hnT)
      norm_num
      linarith only [h])
  have hLast : b n = T := if_pos rfl
  have hY' := projectedValidPrefix_add_final t ht hnT d₁ hd₁ hY (hLast ▸ hFlow₁ n le_rfl)
  have hZ' := projectedValidPrefix_add_final t ht hnT d₂ hd₂ hZ (hLast ▸ hFlow₂ n le_rfl)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,intervalIntegral.integral_const_mul,d₁,d₂] at hY' hZ'
  exact ⟨hY'.trans_eq (by ring),hZ'.trans_eq (by ring)⟩

end FixedMass

