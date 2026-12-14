import FixedMass.PhysicalProjectedValidPrefixFlow
import FixedMass.PhysicalArityProfileValidMarks
import FixedMass.CumulantCovarianceForcing
import FixedMass.ScreeningClockIndex
import FixedMass.CumulantNormAlgebra

/-! The two Volterra inequalities on the physical active-prefix curves.
Each observation uses precisely the prefixes reached by its own clock. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalProjectedClockForcingUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
theorem exists_physicalProjectedClockForcing_bounds {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α G B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hG : 0 ≤ G)
    (hB : 16 ≤ B) (hc : 0 < c) (N : ℕ) :
    ∃ C₁ C₂ J₁ J₂ L₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ J₁ ∧ 0 ≤ J₂ ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : Monotone t) (h₀ : t 0 = 0)
      {S : ℝ}, t n ≤ S →
      ∀ {A₀ A₁ B₁ Bcrude U₃ D₁ D₂ : ℝ}, 0 ≤ A₀ → 0 ≤ A₁ → 0 ≤ B₁ → 0 ≤ Bcrude → 0 ≤ U₃ →
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U' (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U' j).operator
      let F₁ (T : ℝ) (z : Fin 1 → UnitTorus) := physicalOrdinaryScheduleCumulant (r₀ := r₀)
        P hm (mul_pos hα (sq_pos_of_pos (hr T))) U L (Q 0) 1 0 (Fin.cons 0 z ∘ physicalMeanEndpointOrder)
      let F₂ (T : ℝ) (z : Fin 3 → UnitTorus) := physicalOrdinaryScheduleCumulant (r₀ := r₀)
        P hm (mul_pos hα (sq_pos_of_pos (hr T))) U L (Q 0) 2 0 (Fin.cons 0 z ∘ coarseCovarianceOrder)
      let a (j : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ j) (ht₀ s) (V j s) 1‖
      let y (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (ht₀ s) (fun _ : Fin 1 ↦ V j s) physicalMeanEndpointOrder))
      let z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (ht₀ s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (ht₀ s) (V j s) (r s) 8
      let b (j : ℕ) := if j=n then S else t (j+1)
      let Qlast (j : ℕ) := Q (j+1) (Fin.last j)
      let f (s : ℝ) := y (screeningClockPrefixIndex t n s) s
      let g (s : ℝ) := z (screeningClockPrefixIndex t n s) s
      let X (T u : ℝ) := g u+(A₀^2+A₀*f u+Real.exp (-2*(T-u))*(f u)^2)
      let Y (u : ℝ) := 2*U₃+4*((A₁+f u)*min Bcrude (B₁+g u))
      r S ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (Qlast j).radius = r (t (j+1))) →
      (∀ j ≤ n, (r (b j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((U' j).operator ω)) →
      (∀ j < n, 2*Real.pi*(Qlast j).radius ≤ 1 ∧ 4*(α*(Qlast j).radius^2) ≤ 1 ∧
        (Qlast j).width = B*(Qlast j).radius ∧ (Qlast j).width ≤ 8 ∧ 0 < (Qlast j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ G*(Qlast j).radius) →
      (∀ j < n, (μ j) {p | screeningEnergy m hm (Qlast j) (physicalScreeningOnProduct m hm U (Q j)) p 0 <
        5*(Qlast j).delta} ≤ ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ j ≤ n, ∀ u ∈ Ioo (t j) (b j), a j u ≤ A₀ ∧ q j u 1 ≤ ENNReal.ofReal (A₁+y j u) ∧
        q j u 2 ≤ ENNReal.ofReal (min Bcrude (B₁+z j u)) ∧ q j u 3 ≤ ENNReal.ofReal U₃) →
      (∀ T ∈ Icc 0 S, ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₁ T)) ≤ D₁ ∧
        ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₂ T)) ≤ D₂*Real.exp (-2*T)) →
      (∀ T ∈ Icc 0 S, IntervalIntegrable (X T) volume 0 T ∧
        IntervalIntegrable (fun u ↦ Y u*Real.exp (-2*(T-u))) volume 0 T) →
      ∀ T ∈ Icc 0 S, f T ≤ D₁+C₁*(∫ u in (0 : ℝ)..T,X T u)+(n : ℝ)*J₁*L⁻¹^N ∧
        g T ≤ D₂*Real.exp (-2*T)+C₂*(∫ u in (0 : ℝ)..T,Y u*Real.exp (-2*(T-u)))+(n : ℝ)*J₂*L⁻¹^N := by
  obtain ⟨C₁,C₂,J₁,J₂,L₀,hC₁,hC₂,hJ₁,hJ₂,hL₀,hFlow⟩ :=
    exists_physicalProjectedValidPrefixFlow_le (P := P) hm hδ hα hα' hG hB hc N
  refine ⟨C₁,C₂,J₁,J₂,L₀,hC₁,hC₂,hJ₁,hJ₂,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q t ht h₀ S hnS
    A₀ A₁ B₁ Bcrude U₃ D₁ D₂ hA₀ hA₁ hB₁ hBc hU₃ r hr ht₀ U μ U' V F₁ F₂ a y z q b Qlast f g X Y
    hS hPrefix hRadius hRatio hPost hGeom hRare hBound hInit hI T hTS
  let l := screeningClockPrefixIndex t n T
  have hl : l ≤ n := screeningClockPrefixIndex_le t n T
  have hi : t 0 ≤ T := h₀.symm ▸ hTS.1
  have hlT : t l ≤ T := screeningClockPrefixIndex_time_le hi
  have hTl : T ≤ b l := (screeningClockPrefixIndex_mem_interval ⟨hi,hTS.2⟩).2
  let b' (j : ℕ) := if j=l then T else t (j+1)
  have hB (j : ℕ) (hj : j ≤ l) : b' j ≤ b j := by
    by_cases h : j=l
    · subst j
      exact (if_pos rfl).le.trans hTl
    · have h' : j ≠ n := ne_of_lt ((Nat.lt_of_le_of_ne hj h).trans_le hl)
      simp only [b',b,if_neg h,if_neg h',le_refl]
  have hB₂ (j : ℕ) (hj : j ≤ l) (u : ℝ) (hu : u ∈ Ioo (t j) (b' j)) :
      screeningClockPrefixIndex t n u = j := by
    refine screeningClockPrefixIndex_eq_of_mem ht (hj.trans hl) hu.1.le ?_
    by_cases hn : j=n
    · exact Or.inl hn
    · right
      by_cases hjl : j=l
      · subst j
        exact (hu.2.trans_le (if_pos rfl).le).trans (screeningClockPrefixIndex_lt_next (Nat.lt_of_le_of_ne hl hn))
      · exact hu.2.trans_le (if_neg hjl).le
  have hrMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hR (j : ℕ) (hj : j ≤ l) : (r (b' j))^2 ≤ (1+δ/2)*(r (t j))^2 :=
    (pow_le_pow_left₀ (hr _).le (hrMon (hB j hj)) _).trans (hRatio j (hj.trans hl))
  have hrT : r T ≤ 1 := (hrMon hTS.2).trans hS
  have hD₁' (j : ℕ) (hj : j ≤ l) (u : ℝ) (hu : u ∈ Ioo (t j) (b' j)) :
      z j u+((a j u)^2+a j u*y j u+(r u/r T)^2*(y j u)^2) ≤ X T u := by
    have he := hB₂ j hj u hu
    have hAu := (hBound j (hj.trans hl) u ⟨hu.1,hu.2.trans_le (hB j hj)⟩).1
    have ha₀ : 0 ≤ a j u := by dsimp only [a]; positivity
    have hy : 0 ≤ y j u := scaledCumulantNorm_nonneg (hr u) (4-2*(1:ℤ)) _
    have hexp : (r u/r T)^2 = Real.exp (-2*(T-u)) := by
      rw [clockRadius_div hr₀ T u,← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    dsimp only [X,f,g]
    rw [he,hexp]
    exact add_le_add_left (add_le_add_right
      (add_le_add (pow_le_pow_left₀ ha₀ hAu 2) (mul_le_mul_of_nonneg_right hAu hy)) _) _
  have hD₂' (j : ℕ) (hj : j ≤ l) (u : ℝ) (hu : u ∈ Ioo (t j) (b' j)) :
      0 ≤ Y u ∧ (∑ i : Fin 2,ordinaryHierarchySlotSource i (q j u)) ≤ ENNReal.ofReal (Y u) := by
    have he := hB₂ j hj u hu
    have hy : 0 ≤ y j u := scaledCumulantNorm_nonneg (hr u) (4-2*(1:ℤ)) _
    have hz : 0 ≤ z j u := scaledCumulantNorm_nonneg (hr u) (4-2*(2:ℤ)) _
    have h1 := add_nonneg hA₁ hy
    have h2 := le_min hBc (add_nonneg hB₁ hz)
    obtain ⟨_,hQ₁,hQ₂,hQ₃⟩ := hBound j (hj.trans hl) u ⟨hu.1,hu.2.trans_le (hB j hj)⟩
    dsimp only [Y,f,g]
    rw [he]
    exact ⟨by positivity,ordinaryCovarianceHierarchySource_le_ofReal (q j u) h1 h2 hU₃ hQ₁ hQ₂ hQ₃⟩
  have hI₀ (D : ℝ → ℝ) (hD : IntervalIntegrable D volume 0 T) :
      IntervalIntegrable D volume (t 0) T := by rwa [h₀]
  have hh := hFlow φ W hr₀ hε hBclamp hL strength counterterm l Q t ht hlT (X T) Y hrT
    (fun j hj ↦ hPrefix j (hj.trans_le hl)) (fun j hj ↦ hRadius j (hj.trans_le hl)) hR
    (fun j hj ↦ hPost j (hj.trans hl)) (fun j hj ↦ hGeom j (hj.trans_le hl)) (fun j hj ↦ hRare j (hj.trans_le hl))
    (hI₀ _ (hI T hTS).1) (hI₀ _ (hI T hTS).2) hD₁' hD₂'
  let hT := mul_pos hα (sq_pos_of_pos (hr T))
  have hΘ : α*(r T)^2 = α*cutoffTime r₀ T :=
    congrArg (α*·) (cutoffTime_eq_clockRadius_sq r₀ T).symm
  have hEq {k : ℕ} (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
      (fun z ↦ physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm hT U L (Q l) k T (Fin.cons 0 z ∘ e)) =
        physicalRelativeCumulant (μ l) (ht₀ T) (fun _ : Fin k ↦ V l T) e := by
    funext z
    let w := Fin.cons 0 z ∘ e
    have he := (physicalHeatCumulant_validEffectivePath (I := Fin k) P L (Q l) (r₀ := r₀) hm hT U T)
    change physicalHeatCumulant (μ l) hT (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀
      (physicalScreeningOnProduct m hm U (Q l)).operator T) w =
      physicalHeatCumulant (μ l) (ht₀ T) (fun _ : Fin k ↦ V l T) w
    rw [← he,physicalHeatCumulant_eq_of_time_eq _ hT (ht₀ T) hΘ]
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₀.trans hL))) _
  have hCount : (l : ℝ) ≤ n := by exact_mod_cast hl
  obtain ⟨hInit₁,hInit₂⟩ := hInit T hTS
  have hY₀ := hh.1
  have hZ₀ := hh.2
  change ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (fun z ↦
    physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm hT U L (Q l) 1 T (Fin.cons 0 z ∘ physicalMeanEndpointOrder))) ≤
      ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (fun z ↦
        physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm hT U L (Q 0) 1 (t 0) (Fin.cons 0 z ∘ physicalMeanEndpointOrder)))+
      C₁*(∫ u in (t 0)..T,X T u)+(l : ℝ)*J₁*L⁻¹^N at hY₀
  change ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (fun z ↦
    physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm hT U L (Q l) 2 T (Fin.cons 0 z ∘ coarseCovarianceOrder))) ≤
      ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (fun z ↦
        physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm hT U L (Q 0) 2 (t 0) (Fin.cons 0 z ∘ coarseCovarianceOrder)))+
        C₂*(∫ u in (t 0)..T,Y u*Real.exp (-2*(T-u)))+(l : ℝ)*J₂*L⁻¹^N at hZ₀
  have hYeq : ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (fun z ↦
      physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm hT U L (Q l) 1 T
        (Fin.cons 0 z ∘ physicalMeanEndpointOrder))) = f T := by
    rw [hEq physicalMeanEndpointOrder]
    exact congrArg (fun v ↦ ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal v
      (physicalRelativeCumulant (μ l) (ht₀ T) (fun _ : Fin 1 ↦ V l T) physicalMeanEndpointOrder))) hΘ
  have hZeq : ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (fun z ↦
      physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm hT U L (Q l) 2 T
        (Fin.cons 0 z ∘ coarseCovarianceOrder))) = g T := by
    rw [hEq coarseCovarianceOrder]
    exact congrArg (fun v ↦ ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal v
      (physicalRelativeCumulant (μ l) (ht₀ T) (fun _ : Fin 2 ↦ V l T) coarseCovarianceOrder))) hΘ
  rw [h₀,hYeq] at hY₀
  rw [h₀,hZeq] at hZ₀
  exact ⟨hY₀.trans (add_le_add (add_le_add_right hInit₁ _)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCount hJ₁) hLpow)),
    hZ₀.trans (add_le_add (add_le_add_right hInit₂ _)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCount hJ₂) hLpow))⟩

end FixedMass
