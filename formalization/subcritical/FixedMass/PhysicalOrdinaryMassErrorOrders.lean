import FixedMass.PhysicalOrdinaryMassFromArity
import FixedMass.CovarianceClockExpandedOrders

/-! The quantitative covariance error on an actual physical clock prefix, in terms of the proved arity orders and microscopic inputs. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalOrdinaryMassErrorOrdersUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5300000 in
theorem exists_physicalOrdinaryMassClock_error_of_arity_orders {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α G B c Mcap : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1/4) (hG : 0 ≤ G)
    (hB : 16 ≤ B) (hc : 0 < c) (hMcap : 0 ≤ Mcap) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧
    ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
    L₀ ≤ L → ∀ (strength counterterm : ℝ), 0 < strength → strength < lambdaCritical → ∀ (n : ℕ)
    (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : StrictMono t) (h₀ : t 0 = 0)
    {S : ℝ}, t n ≤ S → S ≤ L → ∀ {A M Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ I : ℝ},
    0 ≤ A → 0 ≤ M → M ≤ Mcap → 0 ≤ Q₁ → 0 ≤ Q₂ → 0 ≤ Q₃ → 0 ≤ Q₄ →
    0 ≤ Z₀ → 0 ≤ Z₁ → 0 ≤ I → (strength^2/L)/discriminant strength ≤ M →
    let r (s : ℝ) := Real.exp s*r₀
    let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
    let hT (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
    let hθ := mul_pos hα (sq_pos_of_pos (hr S))
    let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
    let init := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let U (j : ℕ) := physicalScreeningValidOnProduct hm init (Q j)
    let raw (j : ℕ) := physicalScreeningOnProduct m hm init (Q j)
    let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U j).operator
    let Vraw (j : ℕ) := ordinaryEffectivePath hm r₀ (raw j).operator
    let a (j : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ j) (hT s) (V j s) 1‖
    let b (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) (hT s) (V j s) 2
    let b₀ (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) hθ (Vraw j s) 2
    let a₀ (j : ℕ) (s : ℝ) := ((r s)^2 : ℝ)*physicalArityFullMass (μ j) hθ (Vraw j s) 1
    let h (j : ℕ) (s : ℝ) := a₀ j s+(heatContractionConstant : ℝ)*b₀ j s
    let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (hT s) (V j s) (r s) 8
    let Z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
      (physicalRelativeCumulant (μ j) (hT s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
    let F (T : ℝ) (j : ℕ) := physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm (hT T) (raw j).operator
    let last (j : ℕ) := Q (j+1) (Fin.last j)
    let β (j : ℕ) := if j=n then S else t (j+1)
    (r S)^2 ≤ 1/2 →
    (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
    (∀ j < n, (last j).radius = r (t (j+1))) →
    (∀ j ≤ n, (r (β j))^2 ≤ (1+δ/2)*(r (t j))^2) →
    (∀ j ≤ n, ∀ p, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((U j).operator p)) →
    (∀ j < n, 2*Real.pi*(last j).radius ≤ 1 ∧ 4*(α*(last j).radius^2) ≤ 1 ∧
      (last j).width = B*(last j).radius ∧ (last j).width ≤ 8 ∧ 0 < (last j).delta ∧
      screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ G*(last j).radius) →
    (∀ j < n, (μ j) {p | screeningEnergy m hm (last j) (raw j) p 0 < 5*(last j).delta} ≤
      ENNReal.ofReal (Real.exp (-(c*L)))) →
    (∀ j ≤ n, ∀ s ∈ Icc (t j) (β j), a j s ≤ A ∧ ‖b j s‖ ≤ M ∧ q j s 3 ≤ ENNReal.ofReal Q₃) →
    (∀ j ≤ n, ∀ s ∈ Ioo (t j) (β j), q j s 1 ≤ ENNReal.ofReal Q₁ ∧
      q j s 2 ≤ ENNReal.ofReal (Q₂+Z j s) ∧ q j s 4 ≤ ENNReal.ofReal Q₄ ∧ Z j s ≤ Z₀+Z₁*Real.exp (-2*s)) →
    (∀ T ∈ Icc 0 S, ordinaryCumulantNorm 3 (r T) (F T 0 0) ≤ I*Real.exp (-2*T)) →
    ∀ {g Λ : ℝ}, 0 ≤ g → g ≤ 1 → 1 ≤ Λ → Λ*g ≤ 1 →
    A ≤ C₀*g^2 → M ≤ C₀*g^2 → Q₁ ≤ C₀*Λ*g → Q₂ ≤ C₀*g^2 →
    Q₃ ≤ C₀*Λ*g^4 → Q₄ ≤ C₀*Λ*g^5 → Z₀ ≤ C₀*Λ^2*g^4 → Z₁ ≤ C₀*Λ*g^2 →
    I ≤ C₀*Λ*g^4 →
    (n:ℝ)*L⁻¹^6 ≤ g^5 → (n:ℝ)*L⁻¹^6 ≤ L^(-3:ℝ) →
    ‖b₀ 0 0-(covarianceClockReference strength L 0 : ℂ)‖ ≤ C₀*Λ*g^3 →
    ∀ s ∈ Icc 0 S,
      ‖b₀ (screeningClockPrefixIndex t n s) s-(covarianceClockReference strength L s : ℂ)‖ ≤
        D*(Λ^2*(L*g^5+g^4+g^3)+L*g^4*(r S)^2+L^(-3:ℝ))*Real.exp ((2*rgCoefficient*M)*s) := by
  obtain ⟨Cb,C₃,J₃,Jm,C,K,H,Kb,L₀,hCb,hC₃,hJ₃,hJm,hC,hK,hH,hKb,hL₀,hMass⟩ :=
    exists_physicalOrdinaryMassClock_of_arity_bounds (P := P) hm hδ hα hα' hG hB hc hMcap 6
  let I₀ := heatContractionConstant
  have hI₀ : 0 ≤ I₀ := heatContractionConstant_pos.le
  let C' := 1+C₀+Cb+C₃+J₃+Jm+C+K+H+Kb+(1+m)+2*I₀+(1+I₀)*C₀
  have hC₀' : 0 ≤ C₀ := zero_le_one.trans hC₀
  have hC' : 1 ≤ C' := by
    dsimp only [C']
    linarith only [hC₀',hCb,hC₃,hJ₃,hJm,hC,hK,hH,hKb,hm,hI₀,mul_nonneg (by positivity : 0 ≤ 1+I₀) hC₀']
  have hall : C₀ ≤ C' ∧ Cb ≤ C' ∧ C₃ ≤ C' ∧ J₃ ≤ C' ∧ Jm ≤ C' ∧ C ≤ C' ∧ K ≤ C' ∧ H ≤ C' ∧
      Kb ≤ C' ∧ 1+m ≤ C' ∧ 2*I₀ ≤ C' ∧ (1+I₀)*C₀ ≤ C' := by
    dsimp only [C']
    repeat' constructor
    all_goals linarith only [hC₀',hCb,hC₃,hJ₃,hJm,hC,hK,hH,hKb,hm,hI₀,
      mul_nonneg (by positivity : 0 ≤ 1+I₀) hC₀']
  obtain ⟨hC₀C,hCbC,hC₃C,hJ₃C,hJmC,hCC,hKC,hHC,hKbC,hmC,hI₀C,hTC⟩ := hall
  let D := 16*(32*C'^6)^3
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D,L₀,hD,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm hStrength hCrit n Q t ht h₀
    S hS hSL A M Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ I hA hM hMcap' hQ₁ hQ₂ hQ₃ hQ₄ hZ₀ hZ₁ hI hMref
    r hr hT hθ μ init U raw V Vraw a b b₀ a₀ h q Z F last β hHalf hPrefix hRadius hRatio hPost hGeom hRare
    hBand hArity hInit g Λ hg hg₁ hΛ hSmall hAA hMM hQ₁' hQ₂' hQ₃' hQ₄' hZ₀' hZ₁' hI' hDrop hDrop' hBinit
  have hL₁ := hL₀.trans hL
  have hL₀' : 0 ≤ L := zero_le_one.trans hL₁
  have hS₀ : 0 ≤ S := h₀ ▸ (ht.monotone (Nat.zero_le n)).trans hS
  have hs : S ∈ Icc (t n) (β n) := ⟨hS,(if_pos rfl).ge⟩
  have hFixed := physicalArityFullMass_clock_eq_fixedHeat (P := P) hm hr₀ hα hδ hθ init L (Q n)
    (hRatio n le_rfl) (hPost n le_rfl) S hs
  have hab := hBand n le_rfl S hs
  have hMassA : ‖a₀ n S‖ = a n S := by
    unfold a₀ a
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),← hFixed.1]
  have hMassB : ‖b₀ n S‖ = ‖b n S‖ := congrArg norm hFixed.2.symm
  have hMean : ‖h n S‖ ≤ C'*g^2 := by
    change ‖a₀ n S+(I₀ : ℝ)*b₀ n S‖ ≤ _
    have hProd : ‖(I₀ : ℂ)*b₀ n S‖ ≤ I₀*(C₀*g^2) := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hI₀,hMassB]
      exact mul_le_mul_of_nonneg_left (hab.2.1.trans hMM) hI₀
    exact (norm_add_le _ _).trans ((add_le_add (hMassA.trans_le (hab.1.trans hAA)) hProd).trans
      ((by ring : C₀*g^2+I₀*(C₀*g^2) = ((1+I₀)*C₀)*g^2).le.trans
        (mul_le_mul_of_nonneg_right hTC (sq_nonneg _))))
  let j₃ := (n:ℝ)*J₃*L⁻¹^6
  let jm := (n:ℝ)*Jm*L⁻¹^6
  have hj₃ : 0 ≤ j₃ ∧ j₃ ≤ C'*g^5 := by
    refine ⟨by dsimp only [j₃]; positivity,?_⟩
    rw [show j₃ = J₃*((n:ℝ)*L⁻¹^6) by dsimp only [j₃]; ring]
    exact mul_le_mul hJ₃C hDrop (by positivity) (zero_le_one.trans hC')
  have hjm : 0 ≤ jm ∧ jm ≤ C'*g^4 ∧ jm ≤ C'*L^(-3:ℝ) := by
    refine ⟨by dsimp only [jm]; positivity, ?_, ?_⟩ <;>
      rw [show jm = Jm*((n:ℝ)*L⁻¹^6) by dsimp only [jm]; ring]
    · exact mul_le_mul hJmC (hDrop.trans (pow_le_pow_of_le_one hg hg₁ (by decide)))
        (by positivity) (zero_le_one.trans hC')
    · exact mul_le_mul hJmC hDrop' (by positivity) (zero_le_one.trans hC')
  have hToC (x : ℝ) (hx : 0 ≤ x) : C₀*x ≤ C'*x := mul_le_mul_of_nonneg_right hC₀C hx
  have hErr := @hMass φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm hStrength hCrit n Q t ht h₀
    S hS hSL A M Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ I
    hA hM hMcap' hQ₁ hQ₂ hQ₃ hQ₄ hZ₀ hZ₁ hI hMref hHalf hPrefix hRadius hRatio hPost hGeom hRare
    hBand hArity hInit
  have hNum := @covarianceClock_expanded_orders C' Λ g L S ((r S)^2) m A M Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ I j₃ jm
    Cb C₃ K H Kb C ‖h n S‖ ‖b₀ 0 0-(covarianceClockReference strength L 0 : ℂ)‖
    hC' hΛ hg hg₁ hSmall hS₀ hSL (sq_nonneg (r S))
    ⟨hm.le,hmC⟩ ⟨hA,hAA.trans (hToC _ (by positivity))⟩ ⟨hM,hMM.trans (hToC _ (by positivity))⟩
    ⟨hQ₁,hQ₁'.trans (by have h := hToC (Λ*g) (by positivity); nlinarith only [h])⟩
    ⟨hQ₂,hQ₂'.trans (hToC _ (by positivity))⟩
    ⟨hQ₃,hQ₃'.trans (by have h := hToC (Λ*g^4) (by positivity); nlinarith only [h])⟩
    ⟨hQ₄,hQ₄'.trans (by have h := hToC (Λ*g^5) (by positivity); nlinarith only [h])⟩
    ⟨hZ₀,hZ₀'.trans (by have h := hToC (Λ^2*g^4) (by positivity); nlinarith only [h])⟩
    ⟨hZ₁,hZ₁'.trans (by have h := hToC (Λ*g^2) (by positivity); nlinarith only [h])⟩
    ⟨hI,hI'.trans (by have h := hToC (Λ*g^4) (by positivity); nlinarith only [h])⟩
    hj₃ hjm ⟨hCb,hCbC⟩ ⟨hC₃,hC₃C⟩ ⟨hK,hKC⟩ ⟨hH,hHC⟩ ⟨hKb,hKbC⟩ ⟨hC,hCC⟩ hI₀C
    ⟨norm_nonneg _,hMean⟩
    (hBinit.trans (by have h := hToC (Λ*g^3) (by positivity); nlinarith only [h]))
  intro s hs
  refine (hErr s hs).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  simpa only [D,jm,j₃,mul_assoc,mul_left_comm Jm (n:ℝ),mul_left_comm J₃ (n:ℝ)] using hNum

end FixedMass
