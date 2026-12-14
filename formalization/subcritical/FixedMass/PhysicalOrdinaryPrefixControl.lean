import FixedMass.PhysicalArityProfileScalarEnvelope
import FixedMass.PhysicalInitialOrdinaryHierarchy
import FixedMass.PhysicalOrdinaryCovarianceClosed

/-! The improved ordinary cumulants on any reached physical prefix come
from its rough and rare tails and the actual normalized mean band. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval Topology

noncomputable section
namespace FixedMass

local instance physicalOrdinaryPrefixControlUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6500000 in
theorem UnitTorusMollifier.exists_eventually_physicalOrdinaryPrefix_control
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α G B c Bclamp rate tailRate strength Bmass Count : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hG : 0 ≤ G) (hB : 16 ≤ B) (hc : 0 < c) (hClamp : 0 < Bclamp) (hSize : Bclamp*c^2 ≤ 1/8)
    (hRate : 0 < rate) (hTailRate : 0 < tailRate) (hStrength : 0 < strength)
    (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
    (hCount : 0 ≤ Count) (hk₀ : 1 ≤ k₀)
    (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)) :
    ∃ Zinit : ℝ, 0 ≤ Zinit ∧
      ∀ {Aclip Aband : ℝ}, 0 ≤ Aclip → 0 ≤ Aband →
      ∃ (p : ℕ) (E₀ Y₀ Z₀ Γ₀ : ℝ), 0 ≤ E₀ ∧ 0 ≤ Y₀ ∧ 0 ≤ Z₀ ∧ 1 ≤ Γ₀ ∧
      ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let L := logCutoff ε
      let g := coupling strength ε
      let Γ := Γ₀*(1+Real.log L)^p
      let R := terminalPhysicalRadius ε
      let M := Bmass*g^2
      let d := ((Bmass-(discriminant strength)⁻¹)/3)*g^2
      let E := E₀*covarianceClockErrorRate strength (2*p) L R
      ∀ (hε : 0 < ε) (counterterm : ℝ), |counterterm| * r₀^2 ≤ Aclip*g^2 →
      ∀ (n : ℕ) (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ)
        (ht : StrictMono t) (h₀ : t 0 = 0) {S : ℝ},
      t n ≤ S → S ≤ terminalPhysicalClock c ε → (n : ℝ) ≤ Count*L →
      let hr₀ := mul_pos hc hε
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let init := clampedScreeningInitial hClamp.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U (j : ℕ) := physicalScreeningValidOnProduct hm init (Q j)
      let raw (j : ℕ) := physicalScreeningOnProduct m hm init (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U j).operator
      let hθ := mul_pos hα (sq_pos_of_pos (hr S))
      let b (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) hθ (ordinaryEffectivePath hm r₀ (raw j).operator s) 2
      let y (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (ht₀ s) (fun _ : Fin 1 ↦ V j s) physicalMeanEndpointOrder))
      let z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (ht₀ s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
      let arity (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (ht₀ s) (V j s) (r s) 8
      let β (j : ℕ) := if j=n then S else t (j+1)
      let Qlast (j : ℕ) := Q (j+1) (Fin.last j)
      (r S)^2 ≤ 1/2 → r S ≤ 1 → 2*Real.pi*r S ≤ 1 → 4*(α*(r S)^2) ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (Qlast j).radius = r (t (j+1))) →
      (∀ j ≤ n, (r (β j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ p, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((U j).operator p)) →
      (∀ j ≤ n, screeningScheduleInputReach (Q j)+ε*φ.radius ≤ G*r (t j)) →
      (∀ j < n, 2*Real.pi*(Qlast j).radius ≤ 1 ∧ 4*(α*(Qlast j).radius^2) ≤ 1 ∧
        (Qlast j).width = B*(Qlast j).radius ∧ (Qlast j).width ≤ 8 ∧ 0 < (Qlast j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ G*(Qlast j).radius) →
      (∀ j < n, (μ j) {p | screeningEnergy m hm (Qlast j) (raw j) p 0 < 5*(Qlast j).delta} ≤
        ENNReal.ofReal (Real.exp (-(rate*L)))) →
      (∀ j ≤ n, ∀ s ∈ Icc (t j) (β j),
        let ζ := roughThreshold strength L k₀
        physicalOrdinaryRoughTail P L m hm hr₀ hα init (Q j) s ζ ≤ Real.exp (-(tailRate*L*ζ^2))) →
      (∀ j ≤ n, ∀ s ∈ Icc (t j) (β j),
        |physicalNormalizedMean P L m hm r₀ hClamp.le strength ε (φ.sample W ε)
          (φ.measurable_sample W ε) (Q j) (unitTorusConstantDomain : UnitTorusL2) (counterterm,s)| ≤ Aband*g^2) →
      ∀ j ≤ n, ∀ s ∈ Icc (t j) (β j),
        ‖b j s‖ < M-d ∧
        ‖b j s-(covarianceClockReference strength L s : ℂ)‖ ≤ E*Real.exp ((2*rgCoefficient*M)*s) ∧
        arity j s 1 ≤ ENNReal.ofReal (Γ*g) ∧
        arity j s 3 ≤ ENNReal.ofReal (Γ*g^4) ∧ arity j s 4 ≤ ENNReal.ofReal (Γ*g^5) ∧
        y j s ≤ Y₀*Γ*g^2 ∧ z j s ≤ Zinit*g^2*Real.exp (-2*s)+Z₀*Γ^2*g^4 := by
  have hBmass₀ : 0 ≤ Bmass := (inv_nonneg.mpr (discriminant_pos hStrength hCrit).le).trans hBmass.le
  obtain ⟨Z,hZ,hInitial⟩ := φ.exists_eventually_physicalInitialOrdinaryHierarchy W
    hm hδ hδsmall hα (hα'.trans (by norm_num)) hc hClamp hSize hStrength e₃ e₄
  obtain ⟨Q₀,L₀,hQ₀,hL₀,hCrude⟩ := exists_physicalArityProfile_prefix_scalar_envelope
    (P := P) hm hδ hα hG hTailRate hStrength hk₀
  refine ⟨Z,hZ,?_⟩
  intro Aclip Aband hAclip hAband
  let p := max 36 (5*(k₀+12))
  obtain ⟨I,hI,hIε⟩ := hInitial hAclip (p := p) (le_max_left _ _)
  let A := max Q₀ (max I Z)
  have hAI : I ≤ A := (le_max_left I Z).trans (le_max_right _ _)
  have hAZ : Z ≤ A := (le_max_right I Z).trans (le_max_right _ _)
  have hA : 1 ≤ A := hI.trans hAI
  have hOne : (0:ℝ) ≤ 1 := zero_le_one
  obtain ⟨E,hE,hCov⟩ := exists_eventually_physicalOrdinaryCovariance_closed (P := P)
    hm hδ hα hα' hG hB hc hRate hStrength hCrit hAband hBmass hOne hOne hOne hA hCount e₃ e₄ p
  obtain ⟨Y,D,K,J,L₁,hY,hD,hK,hJ,hL₁,hHier⟩ := exists_physicalOrdinaryHierarchy_from_crude (P := P)
    hm hδ hα hα' hG hB hRate 6 hAband hBmass₀ (sq_nonneg strength) hOne hOne e₃ e₄
  let Γ₀ := K*A^5
  have hΓ₀ : 1 ≤ Γ₀ := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hA)
  refine ⟨p*5,E,Y,D,Γ₀,hE,hY,hD,hΓ₀,?_⟩
  have hD' := eventually_physicalOrdinary_jump_budget hStrength hCount hJ
  have hg₁ := (coupling_tendsto_real_cutoff_zero strength).eventually_le_const zero_lt_one
  filter_upwards [hIε,hCov,tendsto_logCutoff_atTop.eventually_ge_atTop (max L₀ L₁),
    eventually_physicalOrdinaryCovariance_envelope_small strength A K p,
    eventually_terminalPhysicalClock_mem hc,hD',hg₁] with ε hIε hCov hL hSmall hSmax hDrop hg₁
  intro r₀ L g Γ R M d E' hε counterterm hTerm n Q t ht h₀ S hS hSfinal hN
    hr₀ r hr ht₀ init μ U raw V hθ b y z arity β Qlast hHalf hR hπ hTime
    hPrefix hRadius hRatio hPost hReach hGeom hRare hTail hMean
  let l := 1+Real.log L
  let Λ := A*l^p
  let ΛI := I*l^p
  let Dinit := Z*g^2
  have hL₁' : 1 ≤ L := hL₀.trans ((le_max_left _ _).trans hL)
  have hL₀' : 0 ≤ L := zero_le_one.trans hL₁'
  have hg : 0 ≤ g := div_nonneg hStrength.le (Real.sqrt_nonneg _)
  have hl : 1 ≤ l := by dsimp only [l]; linarith only [Real.log_nonneg hL₁']
  have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hl)
  have hΛI : 0 ≤ ΛI := mul_nonneg (zero_le_one.trans hI) (pow_nonneg (zero_le_one.trans hl) _)
  have hΛII : ΛI ≤ Λ := mul_le_mul_of_nonneg_right hAI (pow_nonneg (zero_le_one.trans hl) _)
  have hDini : Dinit ≤ Λ*g^2 := mul_le_mul_of_nonneg_right
    (hAZ.trans (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hl))) (sq_nonneg _)
  have hΓ : K*Λ^5 = Γ := by
    change K*(A*l^p)^5 = (K*A^5)*l^(p*5)
    rw [mul_pow,← pow_mul,← mul_assoc]
  have hE' : E*covarianceClockErrorRate strength (10*p) L R = E' := by
    change E*covarianceClockErrorRate strength (10*p) L R = E*covarianceClockErrorRate strength (2*(p*5)) L R
    rw [show 10*p = 2*(p*5) by omega]
  have hScale : S*g^2 ≤ strength^2 := by
    have hg2 : g^2 = strength^2/L := coupling_sq_eq_of_logCutoff_nonneg hL₀'
    have hLg : L*g^2 = strength^2 := by
      rw [hg2]
      field_simp [ne_of_gt (zero_lt_one.trans_le hL₁')]
    exact (mul_le_mul_of_nonneg_right (hSfinal.trans hSmax.2) (sq_nonneg _)).trans_eq hLg
  have hArity := hCrude φ W hClamp.le hε hr₀ ((le_max_left _ _).trans hL)
    counterterm n Q t ht.monotone hS hR hπ hTime hReach hRatio hPost hTail
    (A := A) (le_max_left Q₀ (max I Z)) (p := p) (le_max_right 36 (5*(k₀+12)))
  have hAmean (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : s ∈ Icc (t j) (β j)) :
      (r s)^2*‖physicalArityFullMass (μ j) (ht₀ s) (V j s) 1‖ ≤ Aband*g^2 := by
    rw [physicalArityFullMass_one_scaled_norm_eq_physicalNormalizedMean_of_entry φ W
      hm hr₀ hα hδ hClamp.le strength counterterm L (Q j) (hRatio j hj) (hPost j hj) hs]
    exact hMean j hj s hs
  obtain ⟨hBinit,hAll⟩ := hIε hε counterterm hTerm (Q 0)
  let F (k : ℕ) (T : ℝ) := physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm
    (mul_pos hα (sq_pos_of_pos (hr T))) init L (Q 0) k (t 0)
  let F₁ (T : ℝ) (z : Fin 1 → UnitTorus) :=
    physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (mul_pos hα (sq_pos_of_pos (hr T))) init L (Q 0) 1 0
      (Fin.cons 0 z ∘ physicalMeanEndpointOrder)
  let F₂ (T : ℝ) (z : Fin 3 → UnitTorus) :=
    physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (mul_pos hα (sq_pos_of_pos (hr T))) init L (Q 0) 2 0
      (Fin.cons 0 z ∘ coarseCovarianceOrder)
  have hInitHigh (T : ℝ) (hT : T ∈ Icc 0 S) :
      aritySpatialScale (r T) 3*endpointAnchoredNorm (r T) 8 (F 3 T) ≤ ENNReal.ofReal (1*(Λ*g)^4) ∧
      aritySpatialScale (r T) 4*endpointAnchoredNorm (r T) 8 (F 4 T) ≤ ENNReal.ofReal (1*(Λ*g)^5) := by
    obtain ⟨h₃,h₄,_,_,_⟩ := hAll T hT.1
    unfold F
    rw [h₀,one_mul,one_mul]
    have h := mul_le_mul_of_nonneg_right hΛII hg
    exact ⟨h₃.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hΛI hg) h _)),
      h₄.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hΛI hg) h _))⟩
  have hInit (T : ℝ) (hT : T ∈ Icc 0 S) :
      ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₁ T)) ≤ Λ*g^2 ∧
      ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₂ T)) ≤ Dinit*Real.exp (-2*T) := by
    obtain ⟨_,_,hY,hZ',_⟩ := hAll T hT.1
    exact ⟨hY.trans (mul_le_mul_of_nonneg_right hΛII (sq_nonneg _)),hZ'⟩
  have hDefect (T : ℝ) (hT : T ∈ Icc 0 S) :
      ordinaryCumulantNorm 3 (r T) (physicalThirdDefectAtHeat (μ 0) (r₀ := r₀) hm (ht₀ T)
        (raw 0).operator 0) ≤ 1*Λ*g^4*Real.exp (-2*T) := by
    rw [one_mul]
    exact (hAll T hT.1).2.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hΛII (pow_nonneg hg _)) (Real.exp_pos _).le)
  have hInitB : ‖b 0 0-(covarianceClockReference strength L 0 : ℂ)‖ ≤ 1*Λ*g^3 := by
    rw [one_mul]
    exact (hBinit hθ).trans (mul_le_mul_of_nonneg_right hΛII (pow_nonneg hg _))
  have hB := @hCov φ W hε Bclamp hClamp.le counterterm n Q t ht h₀ S hS hSfinal hN Dinit
    (mul_nonneg hZ (sq_nonneg _)) hDini hHalf hPrefix hRadius hRatio hPost hGeom hRare hAmean
    hArity hInitHigh hInit hDefect hInitB
  have hb (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : s ∈ Icc (t j) (β j)) :
      (r s)^2*‖physicalArityFullMass (μ j) (ht₀ s) (V j s) 1‖ ≤ Aband*g^2 ∧
        ‖physicalArityFullMass (μ j) (ht₀ s) (V j s) 2‖ ≤ Bmass*g^2 := by
    have hEq := (physicalArityFullMass_clock_eq_fixedHeat (P := P) hm hr₀ hα hδ hθ init L (Q j)
      (hRatio j hj) (hPost j hj) s hs).2
    rw [hEq]
    exact ⟨hAmean j hj s hs,(hB j hj s hs).1.le.trans (sub_le_self _ (mul_nonneg
      (div_nonneg (sub_nonneg.mpr hBmass.le) (by norm_num)) (sq_nonneg _)))⟩
  have hImp := @hHier φ W r₀ ε Bclamp L hr₀ hε hClamp.le ((le_max_right _ _).trans hL)
    strength counterterm n Q t ht.monotone h₀ S hS g Λ Dinit hg hg₁ hΛ
    (mul_nonneg hZ (sq_nonneg _)) hDini hScale hSmall (hDrop n hN).1 hR
    hPrefix hRadius hRatio hPost hGeom hRare hb hArity hInitHigh hInit
  intro j hj s hs
  have hh := hImp j hj s hs
  change arity j s 1 ≤ ENNReal.ofReal ((K*Λ^5)*g) ∧
    arity j s 3 ≤ ENNReal.ofReal ((K*Λ^5)*g^4) ∧ arity j s 4 ≤ ENNReal.ofReal ((K*Λ^5)*g^5) ∧
    y j s ≤ Y*(K*Λ^5)*g^2 ∧ z j s ≤ Dinit*Real.exp (-2*s)+D*(K*Λ^5)^2*g^4 at hh
  rw [hΓ] at hh
  exact ⟨(hB j hj s hs).1,(hB j hj s hs).2.trans_eq (congrArg (·*Real.exp _) hE'),hh⟩

end FixedMass
