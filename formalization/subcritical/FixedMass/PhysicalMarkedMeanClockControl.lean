import FixedMass.PhysicalMarkedMeanClockPrefix
import FixedMass.PhysicalMarkedMeanInitialClock
import FixedMass.PhysicalMarkedMeanSourceReadout
import FixedMass.PhysicalCumulantTransport

/-! Projected marked mean bound on every actual reached stage,
including its microscopic initial value and all inserted jumps. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedMeanClockControlUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4400000 in
theorem UnitTorusMollifier.exists_physicalMarkedMeanClock_control {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    {m δ α A B c u₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : α ≤ 1/4) (hA : 0 ≤ A) (hB : 16 ≤ B) (hc : 0 < c) (hu₀ : 0 < u₀) (N : ℕ) :
    ∃ C Cj L₀ : ℝ, 0 ≤ C ∧ 0 ≤ Cj ∧ 1 ≤ L₀ ∧
      ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε Bclamp L : ℝ} (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ), 0 < strength → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      Bclamp*u₀^2 ≤ 1/8 → |counterterm| * (u₀*ε)^2 ≤ 1/8 →
      ∀ (n : ℕ) (Q : (l : ℕ) → Fin l → ScreeningRadius) (time : ℕ → ℝ)
      (hTime : Monotone time) {T : ℝ}, time 0=0 → time n ≤ T →
      ∀ {O₁ M₂ : ℝ}, 0 ≤ O₁ → 0 ≤ M₂ →
      let r₀ := u₀*ε
      let r (s : ℝ) := r₀*Real.exp s
      let R := r T
      let hr (s : ℝ) := mul_pos (mul_pos hu₀ hε) (Real.exp_pos s)
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos (mul_pos hu₀ hε) s)
      let U₀ := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (i : ℕ) := physicalScreeningValidOnProduct hm U₀ (Q i)
      let raw (i : ℕ) := physicalScreeningOnProduct m hm U₀ (Q i)
      let μ (i : ℕ) := physicalScreeningProductLaw P L (Q i)
      let V (i : ℕ) := ordinaryEffectivePath hm r₀ (U i).operator
      let J (i : ℕ) (s : ℝ) := effectiveMarked (cutoffGreenLog m hm r₀ s) ∘ (U i).operator
      let next (i : ℕ) := if i=n then T else time (i+1)
      let lastStep (i : ℕ) := Q (i+1) (Fin.last i)
      let norm (i : ℕ) (s : ℝ) := scaledCumulantNorm 0 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ i) (ht s) (fun _ : Fin 1 => J i s) physicalMeanEndpointOrder))
      R ≤ 1 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 → 2*((1+α)*r₀^2) ≤ 1 →
      (∀ i < n, Q (i+1) ∘ Fin.castSucc = Q i) →
      (∀ i < n, (lastStep i).radius = r (time (i+1))) →
      (∀ i ≤ n, (r (next i))^2 ≤ (1+δ/2)*(r (time i))^2) →
      (∀ i ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (time i)) (3*δ) ((U i).operator ω)) →
      (∀ i < n, 2*Real.pi*(lastStep i).radius ≤ 1 ∧ 4*(α*(lastStep i).radius^2) ≤ 1 ∧
        (lastStep i).width = B*(lastStep i).radius ∧ (lastStep i).width ≤ 8 ∧ 0 < (lastStep i).delta ∧
        screeningScheduleInputReach (Q (i+1))+ε*φ.radius ≤ A*(lastStep i).radius) →
      (∀ i < n, (μ i) {p | screeningEnergy m hm (lastStep i) (raw i) p 0 < 5*(lastStep i).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), physicalMarkedArityProfile (μ i) (ht s) (V i s) (J i s) (r s) 8 2 ≤
        ENNReal.ofReal M₂ ∧ physicalArityProfile (μ i) (ht s) (V i s) (r s) 8 1 ≤ ENNReal.ofReal O₁) →
      ∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), norm i s ≤
        C*((coupling strength ε+r₀^2*|counterterm|)^2+r₀^2*|counterterm|+M₂+O₁)+(n:ℝ)*(Cj*L⁻¹^N) := by
  obtain ⟨C₀,hC₀,hInit⟩ := φ.exists_physicalMarkedMean_initialClock_le hm hδ hδsmall hα hu₀
  obtain ⟨C₁,Cj,L₀,hC₁,hCj,hL₀,hFlow⟩ := exists_validProjectedMarkedMean_clockPrefix_le (P := P)
    hm hδ hα hα' hA hB hc N
  obtain ⟨J₀,hJ₀,hMean⟩ := exists_physicalMarkedClock_zeroMode_and_mean_le hm hδ hα
  let C := max C₀ (max C₁ (C₁*J₀))
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨C,Cj,L₀,hC,hCj,hL₀,?_⟩
  intro W ε Bclamp L hε hCl hL strength counterterm hStr hε₁ hClear hSize hTerm n Q time hTime T hZero hT
    O₁ M₂ hO₁ hM₂ r₀ r R hr ht U₀ U raw μ V J next lastStep norm hR hπ hTime' hInitTime hPrefix hRadius hRatio
    hPost hGeom hRare hArity i hi s hs
  have hr₀ : 0 < r₀ := mul_pos hu₀ hε
  have hMon : Monotone r := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hNext (k : ℕ) (hk : k≤n) : next k ≤ T := by
    rcases hk.lt_or_eq with hk' | hk'
    · exact (if_neg hk'.ne).le.trans ((hTime (Nat.succ_le_of_lt hk')).trans hT)
    · subst k
      exact (if_pos rfl).le
  have hSmall (u : ℝ) (hu : u ≤ T) : r u ≤ 1 ∧ 2*Real.pi*r u ≤ 1 ∧ 4*(α*(r u)^2) ≤ 1 := by
    have h := hMon hu
    exact ⟨h.trans hR,(mul_le_mul_of_nonneg_left h (by positivity)).trans hπ,
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr u).le h 2) hα.le)
        (by norm_num)).trans hTime'⟩
  have hRad₀ : r 0=r₀ := by simp [r]
  have hs₀ : 0 ≤ s := (hZero ▸ hTime (Nat.zero_le i)).trans hs.1
  have hRS : r₀ ≤ r s := hRad₀ ▸ hMon hs₀
  let next' (j : ℕ) := if j=i then s else time (j+1)
  have hLess (j : ℕ) (hj : j ≤ i) : next' j ≤ next j := by
    rcases hj.lt_or_eq with hj' | hj'
    · rw [show next' j = time (j+1) from if_neg hj'.ne,show next j = time (j+1) from if_neg (hj'.trans_le hi).ne]
    · subst j
      exact (if_pos rfl).le.trans hs.2
  have hGap (j : ℕ) (hj : j≤n) (u : ℝ) (hu : u ∈ Icc (time j) (next j)) (ω) :
      physicalScreeningGapAt m hm (hr u) δ ((U j).operator ω) :=
    physicalScreeningGapAt_between hm (hr (time j)) (hr u) hδ (hMon hu.1)
      ((pow_le_pow_left₀ (hr u).le (hMon hu.2) 2).trans (hRatio j hj)) _ (hPost j hj ω)
  let X := 2*M₂+2*J₀*O₁
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hSource (j : ℕ) (hj : j ≤ i) (u : ℝ) (hu : u ∈ Ioo (time j) (next' j)) := by
    have hu' : u ∈ Icc (time j) (next j) := ⟨hu.1.le,hu.2.le.trans (hLess j hj)⟩
    have hg := hGap j (hj.trans hi) u hu'
    obtain ⟨hr₁,hrπ,hrtime⟩ := hSmall u (hu'.2.trans (hNext j (hj.trans hi)))
    have hUniform := (hMean (μ j) hr₀ (U j) u hr₁ hrπ hrtime (.of_forall hg)).2
    exact physicalMarkedMeanClock_source_le_of_arities hm hr₀ (ht u) hδ hε hCl φ W strength counterterm L (Q j) u
      hM₂ hO₁ hJ₀ hg (hArity j (hj.trans hi) u hu').1 (hArity j (hj.trans hi) u hu').2 hUniform
  have hSize' : (r₀:ℝ) ≤ 1 ∧ 2*Real.pi*r₀ ≤ 1 ∧ 4*(α*r₀^2) ≤ 1 := by
    simpa only [hRad₀] using hSmall 0 (hs₀.trans (hs.2.trans (hNext i hi)))
  let hS := mul_pos hα (sq_pos_of_pos (hr s))
  let F (j : ℕ) (u : ℝ) := physicalRelativeCumulant (μ j) hS (fun _ : Fin 1 => J j u) physicalMeanEndpointOrder
  have hInit' := hInit W (L := L) hCl hε hStr hε₁ hClear hSize hTerm hSize'.1 hSize'.2.1 hInitTime hRS (Q 0)
  have hShape : scaledCumulantNorm 0 (r s) (removeCumulantDiagonal (α*(r s)^2) (F 0 (time 0))) ≤
      C₀*((coupling strength ε+r₀^2*|counterterm|)^2+r₀^2*|counterterm|) := by
    have hDiv : r₀/r s ≤ 1 := (div_le_iff₀ (hr s)).mpr (by simpa only [one_mul] using hRS)
    have hFac : (r₀/r s)^2 ≤ 1 := (pow_le_pow_left₀ (div_nonneg hr₀.le (hr s).le) hDiv 2).trans_eq (by norm_num)
    rw [hZero]
    exact hInit'.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₀ hFac) (by positivity))
  have hFlow' := hFlow φ W hr₀ hε hCl hL strength counterterm i Q time hTime hs.1 X hX
    (hSmall s (hs.2.trans (hNext i hi))).1 (fun j hj => hPrefix j (hj.trans_le hi))
    (fun j hj => hRadius j (hj.trans_le hi))
    (fun j hj => (pow_le_pow_left₀ (hr _).le (hMon (hLess j hj)) 2).trans (hRatio j (hj.trans hi)))
    (fun j hj => hPost j (hj.trans hi)) (fun j hj => hGeom j (hj.trans_le hi))
    (fun j hj => hRare j (hj.trans_le hi)) hSource
  have hτ : cutoffTime r₀ s = (r s)^2 := cutoffTime_eq_logRadius_sq _ _
  have hHeatAux {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u=v) :
      physicalRelativeCumulant (μ i) hu (fun _ : Fin 1 => J i s) physicalMeanEndpointOrder =
      physicalRelativeCumulant (μ i) hv (fun _ : Fin 1 => J i s) physicalMeanEndpointOrder := by subst v; rfl
  have hHeat : physicalRelativeCumulant (μ i) (ht s) (fun _ : Fin 1 => J i s) physicalMeanEndpointOrder = F i s :=
    hHeatAux (ht s) hS (congrArg (α*·) hτ)
  change scaledCumulantNorm 0 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
    (physicalRelativeCumulant (μ i) (ht s) (fun _ : Fin 1 => J i s) physicalMeanEndpointOrder)) ≤ _
  rw [hHeat,hτ]
  refine hFlow'.trans ?_
  let b := (coupling strength ε+r₀^2*|counterterm|)^2+r₀^2*|counterterm|
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hC₁C : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCJC : C₁*J₀ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hiL : (i:ℝ)*(Cj*L⁻¹^N) ≤ (n:ℝ)*(Cj*L⁻¹^N) := by
    have hLp : 0 ≤ L := zero_le_one.trans (hL₀.trans hL)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)
  have hNum : C₁*X/2 ≤ C*M₂+C*O₁ := by
    have hEq : C₁*X/2 = C₁*M₂+(C₁*J₀)*O₁ := by dsimp only [X]; ring
    rw [hEq]
    exact add_le_add (mul_le_mul_of_nonneg_right hC₁C hM₂) (mul_le_mul_of_nonneg_right hCJC hO₁)
  have hInitC := hShape.trans (mul_le_mul_of_nonneg_right hC₀C (show 0 ≤ b by dsimp only [b]; positivity))
  change scaledCumulantNorm 0 (r s) (removeCumulantDiagonal (α*(r s)^2) (F 0 (time 0)))+
    C₁*X/2+(i:ℝ)*(Cj*L⁻¹^N) ≤ C*(b+M₂+O₁)+(n:ℝ)*(Cj*L⁻¹^N)
  linarith only [hInitC,hNum,hiL]

end FixedMass
