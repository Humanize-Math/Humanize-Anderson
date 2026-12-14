import FixedMass.PhysicalFixedMassParameterChoice
import FixedMass.PhysicalOrdinaryUniformRate
import FixedMass.PhysicalTerminalContinuationEntrance
import FixedMass.PhysicalTerminalOrdinaryBeforeMargin
import FixedMass.PhysicalTerminalMarkedActivation
import FixedMass.PhysicalTerminalMarkedHighZoomNoFailure
import FixedMass.PhysicalTerminalShootingFromProbabilities
import FixedMass.PhysicalTerminalSelectionFromShooter
import FixedMass.PhysicalFixedMassIndependentConclusion
import FixedMass.PhysicalFixedMassNativeObservable
import FixedMass.RareMarkedResponseMargin
import FixedMass.Talenti

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance fixedMassV9JointMeasurable : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
local instance fixedMassV9JointBorel : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 4000 in
private theorem exists_fixed_mass_selected_history_of_talenti
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m strength : ℝ} (hm : 0 < m) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (hTalenti : TalentiSharpSobolev4) :
    ∃ (ν γ δ a α : ℝ) (ha : 1 < a) (hα : 0 < α),
      ν ∈ Ioo (0:ℝ) 1 ∧ 0 < γ ∧ 0 < δ ∧ δ ≤ 1/4 ∧ a^2 ≤ 1+δ/2 ∧ α ≤ 1/4 ∧
      (∀ t ∈ Icc (0:ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4*(1-t)+γ < ldBudget strength ν t)) ∧
      (∀ Breq Dreq : ℝ, 0 < Breq → 0 < Dreq →
        ∃ cRough > 0, GeometricTerminalUnmarkedSelectionData P φ W hm ha hα δ strength ν cRough 5 Breq Dreq) := by
  classical
  letI : IsProbabilityMeasure (P : Measure Ω) := inferInstance
  let Jstar := responseFlow strength 1
  have hJ : 1 ≤ Jstar := by
    simpa only [responseFlow_initial] using
      (responseFlow_pos_le_terminal hStrength hCrit (t := 0) zero_le_one).2
  obtain ⟨ν,γ,δ,a,α,hν,hγ,hBudget,hδ,hδsmall,hδmargin,ha,hStep,haLog,hα,hαsmall,hαstep⟩ :=
    exists_physicalFixedMass_geometric_parameters_v9 hStrength hCrit hJ
  let κ := 1-Real.sqrt (1-ν)
  have hκ : 0 < κ := (marked_activation_margins hStrength hCrit hν.1 hν.2.le (t := 0) zero_le_one).1
  have hκ₁ : κ < 1 := sub_lt_self 1 (Real.sqrt_pos.mpr (sub_pos.mpr hν.2))
  have hδLe : 6*δ ≤ 6*Jstar*δ := calc
    _ = (6*1)*δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by norm_num)) hδ.le
  have hδMark : 6*δ < κ := hδLe.trans_lt hδmargin
  have hMarkBudget : 6*δ*responseFlow strength 1 < κ := by
    calc
      _ = 6*Jstar*δ := by dsimp only [Jstar]; ring
      _ < _ := hδmargin
  let k₀ : ℕ := 4
  have hk₀ : 1 ≤ k₀ := by decide
  let e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1) := Fintype.equivOfCardEq (by norm_num)
  let e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1) := Fintype.equivOfCardEq (by norm_num)
  have hα₄ := hαsmall.le.trans (by norm_num : (1:ℝ)/32 ≤ 1/4)
  have hα₁₀ := hαsmall.le.trans (by norm_num : (1:ℝ)/32 ≤ 1/10)
  have hBudget' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (hBudget t ht).1
  let z₁ : ℝ := 1/2
  have hz₁ : 0 < z₁ := by norm_num [z₁]
  have hz₁₁ : z₁ ≤ 1 := by norm_num [z₁]
  let Bmass := (discriminant strength)⁻¹ + 1
  have hDisc := discriminant_pos hStrength hCrit
  have hBmass : (discriminant strength)⁻¹ < Bmass := lt_add_of_pos_right _ one_pos
  have hBmass₀ : 0 ≤ Bmass := (inv_nonneg.mpr hDisc.le).trans hBmass.le
  have hSob : 0 < Real.sqrt sobolevSq := by
    apply Real.sqrt_pos.mpr
    unfold sobolevSq
    positivity
  obtain ⟨Bshoot,hBshoot,hShoot⟩ :=
    exists_geometricTerminalUnmarkedSelectionData_of_bounded_ordinary_continuation_weak_cutoff hm hδ hδsmall
  obtain ⟨Bbefore,hBbefore,hBefore⟩ := exists_eventually_physicalTerminalOrdinary_beforeMargin_uniform hm hδ hδsmall
  obtain ⟨Bentry,hBentry,hEntry⟩ := exists_eventually_physicalTerminalContinuation_entrance hm hδ hδsmall hα hα₁₀ hz₁
  obtain ⟨Bprob,hBprob,hProbs⟩ := exists_eventually_physicalTerminalShooting_bounded_inputs hm hδ hδsmall
  obtain ⟨Bmarked,hBmarked,hHighMarked⟩ :=
    exists_physicalTerminalMarked_highZoom_no_failure hm hδ hδsmall
  obtain ⟨Dmarked,hDmarked,hMarked⟩ := exists_eventually_physicalTerminalMarked_activation_half_of_highZoom
    hTalenti φ W hStrength hCrit hν.1.le hν.2.le hm hδ hδMark
  have hData : ∀ Breq Dreq : ℝ, 0 < Breq → 0 < Dreq →
      ∃ cRough > 0, GeometricTerminalUnmarkedSelectionData P φ W hm ha hα δ strength ν cRough (k₀+1) Breq Dreq := by
    intro Breq Dreq hBreq hDreq
    let Bbase := max Breq (max Bshoot (max Bbefore (max Bentry Bprob)))
    let B := max Bbase Bmarked
    have hBbase : Bbase ≤ B := le_max_left _ _
    have hMarkedB : Bmarked ≤ B := le_max_right _ _
    let D := max Dreq Dmarked
    have hB : Breq ≤ B := (le_max_left _ _).trans hBbase
    have hShootB : Bshoot ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hBbase
    have hBeforeB : Bbefore ≤ B := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hBbase
    have hEntryB : Bentry ≤ B := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hBbase
    have hProbsB : Bprob ≤ B := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hBbase
    have hB₀ : 0 < B := hBreq.trans_le hB
    have hD : 0 < D := hDreq.trans_le (le_max_left _ _)
    obtain ⟨c,hc,hcOne,hSize⟩ := exists_physicalFixedMass_microscopic_constant hD.le
    obtain ⟨bInit,hbInit,hEntry'⟩ := hEntry hEntryB φ W hc ha hD.le hStep hSize hStrength hk₀
    obtain ⟨Bbudget,rateMax,hBbudget,hrateMax,hBefore'⟩ := hBefore hBeforeB φ W (M := 1) hc ha haLog hα hα₄
      hD hStep hSize hγ hStrength hCrit hBmass hz₁ hz₁₁ hk₀ zero_le_one hκ hκ₁.le hTalenti e₃ e₄
    obtain ⟨rate,before,hRate,hRateBefore,hCap,hRateBudget,hDecay⟩ := exists_physicalOrdinary_uniform_margin_rates
      hBbudget (mul_nonneg hBmass₀ (sq_nonneg strength)) one_pos hκ₁ hSob (lt_min hbInit hrateMax) hγ
    obtain ⟨Bweak,Cweak,dWeak,hBweak,hCweak,hdWeak,hEntry''⟩ := hEntry' hRate
      (hRateBefore.le.trans (hCap.trans (min_le_left _ _)))
    let K := max 1 (max Bweak (Cweak/strength))
    let cRough := min rate dWeak
    have hK : 1 ≤ K := le_max_left _ _
    have hcRough : 0 < cRough := lt_min hRate hdWeak
    have hRoughRate : cRough ≤ rate := min_le_left _ _
    have hRoughWeak : cRough ≤ dWeak := min_le_right _ _
    have hDecay' := hDecay z₁ ⟨hz₁.le,hz₁₁⟩
    obtain ⟨A,Cstar,hA,hCstar,hSelect⟩ := hShoot P φ W (K := K) (z₁ := z₁) hShootB hB (le_max_left _ _)
      hc ha hα hα₄ hD hStep hSize hStrength hCrit hBmass hk₀ hγ hcRough hz₁ hBudget' e₃ e₄
    let ζ (ε : ℝ) := roughThreshold strength (logCutoff ε) k₀
    let weakLower (ε : ℝ) := max (Bweak*ζ ε) (Cweak/Real.sqrt (logCutoff ε))
    let rareRate := physicalTerminalGeometricRareRate strength ν c a
    let guards (_ _ : ℝ) (_ : ℕ) (_ : ℝ) : Prop := True
    let I (ε : ℝ) := {C : ℝ // 0 < ε ∧ |C| * (c*ε)^2 ≤ Cstar*(coupling strength ε)^2}
    let n (ε : ℝ) := screeningCount (c*ε) a (terminalPhysicalRadius ε)
    have hPar : ∀ᶠ ε in cutoffFilter,
        weakLower ε ≤ K*ζ ε ∧ cRough ≤ rate ∧ cRough ≤ dWeak ∧ ∀ j < n ε, γ ≤ rareRate ε j := by
      filter_upwards [tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ),Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)]
        with ε hL hε
      exact ⟨physicalContinuation_weakLower_le hStrength hL hCweak.le k₀,hRoughRate,hRoughWeak,
        fun j hj ↦ physicalTerminalGeometricRareRate_ge (B := B) (δ := δ) hc hε.1 hε.2 ha hBudget' ⟨j,hj⟩⟩
    have hEntrance := (hEntry'' hCstar.le).mono fun ε hε (p : I ε) ↦
      hε p.2.1 p.val (2*A) (rareRate ε) (guards ε p.val) (guards ε p.val) p.2.2
    have hMargin := hBefore' hCstar.le (by positivity : 0 ≤ 2*A) hK (hRate.trans hRateBefore)
      (hCap.trans (min_le_right _ _)) hcRough hDecay'.1 hRateBudget (fun _ ↦ rate) weakLower (fun _ ↦ dWeak)
      rareRate guards guards hPar (hEntrance.mono fun ε h p ↦ ⟨(h p).1,(h p).2.2⟩)
    have hAband : 0 ≤ 2*A := by positivity
    have hMarkedContradiction := hHighMarked hMarkedB φ W hc ha haLog hα hα₄ hD hStep hSize hStrength hCrit
      hBmass hν.1 hν.2.le hTalenti hMarkBudget hγ hcRough hk₀ hCstar.le hAband hz₁ hK e₃ e₄
      (fun _ ↦ rate) weakLower (fun _ ↦ dWeak) guards guards
    have hRare := hMarked (B := B) (c := c) (a := a) (α := α) (Sclip := Cstar) (Aband := 2*A) (z₁ := z₁)
      (le_max_right Dreq Dmarked) hD.le hc ha hB₀ hα (k₀ := k₀) (fun _ ↦ rate) weakLower (fun _ ↦ dWeak) guards guards
      (by
        intro ε j t hFail ht hZoom hFrac
        exact hMarkedContradiction ε j hFail.1 hFail.2.1 hFail.2.2
          (hFail.1.eventually hPar) ((hFail.1.eventually hEntrance).mono fun n hn ↦ hn (j n).1) hZoom ht hFrac)
    have hBound := hProbs hProbsB φ W hc ha hα hD.le hStep hSize hStrength hγ hRate.le hRateBefore hDecay'.2
      hz₁ hk₀ hCweak.le hBudget' hEntrance hMargin hRare
    refine ⟨cRough,hcRough,hSelect (fun _ ↦ rate) ζ (fun _ ↦ z₁) weakLower (fun _ ↦ dWeak) guards guards ?_⟩
    filter_upwards [hBound] with ε hBound
    dsimp only
    intro hε
    exact ⟨le_rfl,(hBound hε).1,(hBound hε).2.1,hRoughRate,hRoughWeak,le_rfl,(hBound hε).2.2⟩
  exact ⟨ν,γ,δ,a,α,ha,hα,hν,hγ,hδ,hδsmall,hStep,hα₄,hBudget,hData⟩

/-- The fixed-mass limit in the strong distribution topology, with the
counterterm centered by the physical Gaussian–Poisson experiment. -/
theorem fixed_mass_v9_main
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m strength : ℝ} (hm : 0 < m) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) :
    ∃ C : ℝ → ℝ,
      (∃ (B D c a δ : ℝ) (hD : 0 ≤ D) (hc : 0 < c) (ha : 1 < a),
        physicalTerminalCountertermAtZero P φ W hm hc ha hD B δ strength C) ∧
      (∀ ε ∈ Ioo (0:ℝ) 1, ∀ᵐ p ∂(P : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (C ε) (φ.sample W ε p))
          (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε p))) ∧
      Tendsto (fixedMassCanonicalObservedNativeLaw P φ W hm strength C) cutoffFilter
        (𝓝 (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength)) := by
  classical
  obtain ⟨ν,γ,δ,a,α,ha,hα,hν,hγ,hδ,hδsmall,hStep,hα₄,hBudget,hData⟩ :=
    exists_fixed_mass_selected_history_of_talenti (fixedMassIndependentCopyProbability P) φ
      (fixedMassProductFirstWhiteNoise P W) hm hStrength hCrit talenti_sharp_sobolev_four
  let e : Fin 2 × Bool ≃ Fin 4 := Fintype.equivOfCardEq (by norm_num)
  obtain ⟨C,⟨B,D,c,hD,hc,hZero⟩,hInv,hLaw⟩ :=
    canonical_counterterm_and_native_strong_law_of_independent_copy_continuation_history
      P φ W hm hδ hδsmall hStrength hCrit ha hStep hα hα₄ (by decide : 1 ≤ (5:ℕ)) e hν hγ hBudget hData
  exact ⟨C,⟨B,D,c,a,δ,hD,hc,ha,hZero⟩,hInv,hLaw⟩

end FixedMass
