import FixedMass.BoundedContinuationMeanPrefix
import FixedMass.PhysicalContinuationDataInitial
import FixedMass.PhysicalTerminalOrdinaryJumpFromMargin
import FixedMass.PhysicalTerminalContinuationWeak

/-! Assembly on a single physical continuation schedule. The probability
margin is used both on an ordinary interval and after partial insertion. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalContinuationData_tailBefore_antitone
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2)
    (meanConstant tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
    (momentBefore momentJump : ℕ → ℝ → Prop) (C : ℝ) (i : ℕ) (u : ℝ) :
    let d := physicalContinuationData P L m hm hr₀ hα hB strength ε ξ hξ q s f
      meanConstant tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump C
    Antitone (d.tailBefore i u) := by
  intro d z w hzw
  by_cases hi : i ≤ n
  · simp only [d,physicalContinuationData,dif_pos hi]
    exact physicalOrdinaryRoughTail_antitone P L m hm hr₀ hα _ _ _ hzw
  · simp only [d,physicalContinuationData,dif_neg hi,le_refl]

theorem ContinuationData.strictRough_of_margin {d : ContinuationData} {tail : ℝ → ℝ}
    {before : ℝ} (hL : 0 ≤ d.logScale) (hzMin : 0 ≤ d.zMin) (hRate : d.tailConstant ≤ before)
    (hAnti : Antitone tail)
    (hMargin : ∀ z ∈ Icc d.zMin d.zMax, tail (7*z/8) < Real.exp (-(before*d.logScale*z^2))) :
    d.StrictRough tail := by
  intro z hz
  have hObs : 7*z/8 ≤ z := by linarith only [hzMin.trans hz.1]
  have hExp : Real.exp (-(before*d.logScale*z^2)) ≤ d.roughBound z := by
    unfold ContinuationData.roughBound
    rw [neg_mul,neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hRate hL) (sq_nonneg z)))
  exact ((hAnti hObs).trans_lt (hMargin z hz)).trans_le hExp

theorem ContinuationData.boundedInputs_of_margin {N : ℕ} {d : ContinuationData} {before : ℝ}
    (hL : 0 ≤ d.logScale) (hzMin : 0 ≤ d.zMin) (hRate : d.tailConstant ≤ before)
    (hInitial : d.StrictRough (d.tailBefore 0 0))
    (hNext : ∀ i < N, d.tailBefore (i+1) 0 = d.tailDuringJump i 1)
    (hWeak : ∀ i ≤ N, d.History i → d.Rough (d.tailBefore i 0) →
      ∀ u ∈ Icc (0:ℝ) 1, d.weakBefore i u)
    (hMoment : ∀ i ≤ N, d.History i → ∀ u ∈ Icc (0:ℝ) 1,
      d.MeanPrefix i u → d.weakBefore i u → d.momentsBefore i u)
    (hAnti : ∀ i ≤ N, ∀ u ∈ Icc (0:ℝ) 1, Antitone (d.tailBefore i u))
    (hMargin : ∀ i ≤ N, d.History i → ∀ u ∈ Icc (0:ℝ) 1,
      d.MeanPrefix i u → d.weakBefore i u → d.momentsBefore i u →
      ∀ z ∈ Icc d.zMin d.zMax, d.tailBefore i u (7*z/8) < Real.exp (-(before*d.logScale*z^2)))
    (hRare : ∀ i < N, d.History i → d.MeanPrefix i 1 →
      d.weakBefore i 1 → d.momentsBefore i 1 → d.activationProbability i ≤ d.rareBound i/2)
    (hMomentJump : ∀ i < N, d.Rare i → d.MeanPrefix i 1 → d.momentsBefore i 1 →
      ∀ u ∈ Icc (0:ℝ) 1, d.MeanJumpThrough i u → d.momentsDuringJump i u)
    (hJump : ∀ i < N, d.Rare i →
      (∀ z ∈ Icc d.zMin d.zMax, d.tailBefore i 1 (7*z/8) ≤ Real.exp (-(before*d.logScale*z^2))) →
      ∀ u ∈ Icc (0:ℝ) 1, d.StrictRough (d.tailDuringJump i u)) :
    BoundedContinuationInputsWithMeanPrefix N d := by
  have hEntrance (i : ℕ) (hi : i ≤ N) (h : d.History i) : d.Rough (d.tailBefore i 0) := by
    cases i with
    | zero => exact d.rough_of_strict hInitial
    | succ j =>
      rw [hNext j ((Nat.lt_succ_self j).trans_le hi)]
      exact (h j (Nat.lt_succ_self j)).2.2 1 (by norm_num)
  refine ⟨hInitial,hNext,hWeak,hMoment,?_,hRare,hMomentJump,?_⟩
  · intro i hi hHistory u hu hMean hStageWeak hMom
    exact ContinuationData.strictRough_of_margin hL hzMin hRate (hAnti i hi u hu)
      (hMargin i hi hHistory u hu hMean hStageWeak hMom)
  · intro i hi hHistory hActivation hMean u hu _ _
    have hOne : (1:ℝ) ∈ Icc 0 1 := by norm_num
    have hW := hWeak i hi.le hHistory (hEntrance i hi.le hHistory) 1 hOne
    have hM := hMoment i hi.le hHistory 1 hOne hMean hW
    exact hJump i hi hActivation (fun z hz ↦ (hMargin i hi.le hHistory 1 hOne hMean hW hM z hz).le) u hu

theorem roughThreshold_lower_of_one_le {strength L : ℝ} (hStrength : 0 < strength)
    (hL : 1 ≤ L) (k : ℕ) : strength/Real.sqrt L ≤ roughThreshold strength L k := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hPow : 1 ≤ (1+Real.log L)^k := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hL))
  rw [roughThreshold,show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hL₀.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  exact le_mul_of_one_le_right (div_nonneg hStrength.le (Real.sqrt_nonneg _)) hPow

theorem physicalContinuation_weakLower_le {strength L Bweak Cweak : ℝ} (hStrength : 0 < strength)
    (hL : 1 ≤ L) (hCweak : 0 ≤ Cweak) (k : ℕ) :
    let K := max 1 (max Bweak (Cweak/strength))
    let ζ := roughThreshold strength L k
    max (Bweak*ζ) (Cweak/Real.sqrt L) ≤ K*ζ := by
  intro K ζ
  have hζ := roughThreshold_lower_of_one_le hStrength hL k
  have hζ₀ : 0 ≤ ζ := (div_nonneg hStrength.le (Real.sqrt_nonneg _)).trans hζ
  refine max_le (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hζ₀) ?_
  calc
    _ = (Cweak/strength)*(strength/Real.sqrt L) := by field_simp [hStrength.ne']
    _ ≤ (Cweak/strength)*ζ := mul_le_mul_of_nonneg_left hζ (div_nonneg hCweak hStrength.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hζ₀

theorem physicalContinuationData_bounded_of_probability_improvements
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α) {D : ℝ} (hD : 0 ≤ D)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2)
    (meanConstant rate zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
    (C : ℝ) {before : ℝ} (hL : 0 ≤ L) (hzMin : 0 ≤ zMin) (hRate : rate ≤ before) :
    let d := physicalContinuationData P L m hm hr₀ hα hD strength ε ξ hξ q s f
      meanConstant rate zMin zMax weakLower weakRate rareRate (fun _ _ ↦ True) (fun _ _ ↦ True) C
    d.StrictRough (d.tailBefore 0 0) →
    (∀ i < n, d.tailBefore (i+1) 0 = d.tailDuringJump i 1) →
    (∀ i ≤ n, d.History i → d.Rough (d.tailBefore i 0) → ∀ u ∈ Icc (0:ℝ) 1, d.weakBefore i u) →
    (∀ i ≤ n, d.History i → ∀ u ∈ Icc (0:ℝ) 1,
      d.MeanPrefix i u → d.weakBefore i u → d.momentsBefore i u →
      ∀ z ∈ Icc d.zMin d.zMax, d.tailBefore i u (7*z/8) < Real.exp (-(before*L*z^2))) →
    (∀ i < n, d.History i → d.MeanPrefix i 1 → d.weakBefore i 1 → d.activationProbability i ≤ d.rareBound i/2) →
    (∀ i < n, d.activationProbability i ≤ Real.exp (-(rareRate i*L)) →
      (∀ z ∈ Icc zMin zMax, d.tailBefore i 1 (7*z/8) ≤ Real.exp (-(before*L*z^2))) →
        ∀ θ ≥ 0, d.StrictRough (d.tailDuringJump i θ)) →
    BoundedContinuationInputsWithMeanPrefix n d := by
  intro d hInit hNext hWeak hMargin hRare hJump
  -- The analytic callbacks derive the arity estimates directly from the
  -- reached physical history, so no additional moment guard is required.
  have hAnti (i : ℕ) (u : ℝ) : Antitone (d.tailBefore i u) :=
    physicalContinuationData_tailBefore_antitone P L m hm hr₀ hα hD strength ε ξ hξ q s f
      meanConstant rate zMin zMax weakLower weakRate rareRate _ _ C i u
  refine ContinuationData.boundedInputs_of_margin hL hzMin hRate hInit hNext hWeak (fun _ _ _ _ _ _ _ _ ↦ trivial)
    (fun i _ u _ ↦ hAnti i u) hMargin (fun i hi hHistory hMean hW _ ↦ hRare i hi hHistory hMean hW)
    (fun _ _ _ _ _ _ _ _ _ ↦ trivial) ?_
  intro i hi hAct hPre u hu
  have hAct' : d.activationProbability i ≤ Real.exp (-(rareRate i*L)) := by
    rw [← neg_mul]
    exact hAct
  exact hJump i hi hAct' hPre u hu.1

theorem abs_mul_sq_le_of_mem_counterterm_band {C S r₀ : ℝ} (hr₀ : 0 < r₀)
    (hC : C ∈ Icc (-S/r₀^2) (S/r₀^2)) : |C| * r₀^2 ≤ S := by
  have hAbs : |C| ≤ S/r₀^2 := abs_le.mpr ⟨by simpa only [neg_div] using hC.1,hC.2⟩
  exact (le_div_iff₀ (sq_pos_of_pos hr₀)).mp hAbs

end FixedMass
