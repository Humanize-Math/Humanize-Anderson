import PAM4D.TorusSectorNumericalBand
import PAM4D.WilsonActualSectorTrajectory
import PAM4D.TorusSectorSusceptibilityCutoff

/-! Fixed joint cumulants of the actual retained, centered sector parametrix on a bounded Fourier band. -/

open Filter Function Finset MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 4200000 in
theorem torusActualCenteredBandCumulant_uniform_allRadii {p : ℕ} (hp : 2 ≤ p)
    {ρ γ δ c a₀ ν : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀)
    (hδSmall : 2*δ*(Real.exp (2*γ/a₀))^2 ≤ c/2) (hν : 2 < ν)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ {D : ℝ}, 0 ≤ D → ∀ {j : ℕ}, 2 ≤ j → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      (hM : Measurable (torusRealMollifier L (realMollifierDilation4 ε φ)))
      (hB : ∀ a, |torusRealMollifier L (realMollifierDilation4 ε φ) a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVer : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ n : ℕ, Integrable (fun ω => (1+‖A ω‖)^n) P)
      (u m : Fin j → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huS : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      {coupling : ℝ}, coupling ≠ 0 → |coupling| ≤ Λ →
      let ℓ := -Real.log ε
      let N := 2*⌊ℓ⌋₊+1
      let M := 2*N+1
      let g := coupling / Real.sqrt ℓ
      ∀ (n : Fin j → ℕ), (∀ i, 0 < n i ∧ n i ≤ N) → (∑ i, n i) ≤ M →
      ∀ (band : Finset (Grid 4)), band.Nonempty →
      (∀ k ∈ band, ∀ d, |gridPoint (2*Real.pi/L) k d| ≤ D) →
      ∀ (w : Fin j → (↥band × ↥band) → ℂ) {E : ℝ}, 0 ≤ E → (∀ i x, ‖w i x‖ ≤ E) →
      let b (i : Fin j) (q : ℕ) (z : ℂ) := (torusSectorBarePolynomial A hAM hMom N g z).coeff (2*q)
      let F (i : Fin j) (ω : Ω) := (torusSectorMassParametrix (N+1) (torusMultiplication ((g:ℂ) • A ω))
        ((range (N/2+1)).erase 0) (b i) (m i)).coeff (n i)
      let Y (i : Fin j) (k : ↥band × ↥band) (ω : Ω) := torusOperatorKernelCoeff (F i ω) k.1.1 (-k.2.1)
      let Z (i : Fin j) (k : ↥band × ↥band) (ω : Ω) := Y i k ω - ∫ w, Y i k w ∂P
      ‖uvOrderedCumulant P (fun i => numericalBandObservation L band (w i) (Z i))‖ ≤ C*E^j*(g^2)^(j-1) := by
  obtain ⟨Λ,A₁,A₂,Aq,K,hΛ,hA₁,hA₂,_,hK,hW⟩ := wilsonActualSectorTrajectory (P := P) hp
    hρ hρ₁ hγ hδ hδ₁ hc hc₁ ha₀ hδSmall hν hφ hcφ
  refine ⟨Λ,hΛ,?_⟩
  intro D hD
  obtain ⟨Cband,hCband,hBand⟩ := normalized_period_fourierBand_card D hD
  intro j hj
  let Cj := (A₂/wilsonWeight ν 2)*K^(j-2)*wilsonWeight ν j
  let R := ρ*Real.exp (2*γ/a₀)
  let C := Cband^(2*j-1) * (a₀⁻¹^2)^j * R^(2*(j:ℝ)-4)*Cj*Real.exp (δ*R^2*(2*j*(4*D^2)))
  have hCj : 0 ≤ Cj := by dsimp [Cj,wilsonWeight]; positivity
  have hC : 0 ≤ C := by dsimp only [C,R]; positivity
  have hEventually : ∀ᶠ ε : ℝ in 𝓝[>] 0, (j:ℝ) ≤ -Real.log ε :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop _
  refine ⟨C,hC,?_⟩
  filter_upwards [hW,hEventually,wilsonCutoff_eventually hρ hγ] with ε hW hjℓ hCut
  intro L hL₀ B hL W hM hB ξ hξ hVer A hA hAM hMom u m hu huS hm coupling hCoupling hCoup ℓ N M g
    n hn hSum band hBand₀ hSupp w E hE hw b F Y Z
  letI : Nonempty (Fin j) := ⟨⟨0,by omega⟩⟩
  letI : DecidableEq (Fin j) := Classical.decEq _
  let T := PAMTorus L
  have hε := hCut.1
  have hερ := hCut.2.1
  have hjN : j ≤ N+1 := by
    have hℓ : 0 ≤ -Real.log ε := by linarith only [hCut.2.2.2.1]
    have h : j ≤ ⌊-Real.log ε⌋₊ := (Nat.le_floor_iff hℓ).mpr hjℓ
    dsimp [N,ℓ]
    omega
  let huRe (i : Fin j) := hc.trans_le (huS i)
  let hm₀ (i : Fin j) := ha₀.trans_le (hm i)
  let K₀ (i : Fin j) := angledConvolutionResolvent4 L (hu i) (huRe i) (m i) (hm₀ i)
  let Q₀ (i : Fin j) := stochasticNormalizedBarePolynomial A hAM hMom (0 : T) M (K₀ i) g
  let G₀ (_ : Fin j) := monomial 1 (g:ℂ)
  have hG₀ (i : Fin j) : VanishesBelow 1 (G₀ i) := fun d hd => coeff_monomial_of_ne _ (by omega)
  have hQ₀ (i : Fin j) : VanishesBelow 2 (Q₀ i) :=
    stochasticNormalizedBarePolynomial_vanishesBelow_two W hM hB ξ hξ hVer A hA hAM hMom (hu i) (huRe i) (hm₀ i) M g
  let C₀ := Cj*(g^2)^(j-1)
  let φ₀ := realMollifierDilation4 ε φ
  have hφ₀ : Continuous φ₀ := realMollifierDilation4_continuous ε hφ
  have hcφ₀ : HasCompactSupport φ₀ := realMollifierDilation4_hasCompactSupport hε hcφ
  let Y₀ := wilsonSectorLogArityCap (P := P) p u m hu huRe hm₀ hε hδ ρ γ a₀ G₀ Q₀ M A j
  have hCap : Y₀ (wilsonSectorFullEnd ε ρ γ a₀) ≤ ENNReal.ofReal C₀ := by
    refine wilsonSectorLogArityCap_terminal_le p M j ⟨0,by omega⟩ hL W hφ₀ hcφ₀ hM hB ξ hξ hVer A hA hAM hMom
      u m hu huRe hm₀ hG₀ hQ₀ hε hδ hρ hγ ha₀ hερ (by positivity) ?_
    intro t ht
    have hW₀ := (hW hL hε W hM hB ξ hξ hVer A hA hAM hMom u m hu huS hm hCoupling hCoup).2 t ht
    by_cases hj₂ : j = 2
    · subst j
      have hWeight : wilsonWeight ν 2 ≠ 0 := by unfold wilsonWeight; positivity
      simpa only [C₀,Cj,Nat.reduceSub,pow_zero,pow_one,mul_one,div_mul_cancel₀ _ hWeight] using hW₀.2.1
    · refine (hW₀.2.2 j (Finset.mem_Icc.mpr ⟨by omega,hjN⟩)).trans_eq (congrArg ENNReal.ofReal ?_)
      change highCumulantWeight ν (A₂/wilsonWeight ν 2) K (g^2) j = C₀
      unfold C₀ Cj highCumulantWeight
      ring
  let U := (range (M/2+1)).erase 0
  let B₀ (i : Fin j) (q : ℕ) := (Q₀ i).coeff (2*q)
  have hQeq (i : Fin j) : (∑ q ∈ U, monomial (2*q) (B₀ i q)) = Q₀ i :=
    (stochasticNormalizedBarePolynomial_eq_even_sum W hM hB ξ hξ hVer A hA hAM hMom
      (angledResolventHeat4 L (u i) (m i)) (angledResolventHeat4_measurable (hu i) (huRe i))
      (angledResolventHeat4_integrable L (hu i) (huRe i) (m i) (hm₀ i)) M g).symm
  let d (i : Fin j) : Fin (M+1) := ⟨n i,by have := (hn i).2; dsimp [M]; omega⟩
  have hd : d ∈ wilsonRetainedSlotDegrees (Fin j) M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSum⟩
  have hDen (i : Fin j) (k : Grid 4) : a₀ ≤ ‖m i+(squareSum (periodicFrequency L k):ℂ)‖ :=
    (hm i).trans (torusFreeDenominator_angled_lower (hu i) (huRe i).le k)
  have hEnergy (k : Grid 4) (hk : k ∈ band) : squareSum (periodicFrequency L k) ≤ 4*D^2 := by
    calc
      _ ≤ ∑ _d : Fin 4, D^2 := Finset.sum_le_sum fun d _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hSupp k hk d) 2
      _ = _ := by simp
  have hLong := torusSectorNumericalCenteredBandCumulant_le (by omega : 2 ≤ j) hL W hφ₀ hcφ₀ hM hB ξ hξ hVer
    A hA hAM hMom u m hu huRe hm₀ ha₀ hDen hε hδ hρ hγ ha₀ hερ (fun _ => (g:ℂ)) (fun _ => U) B₀
    (fun _ q hq => Nat.pos_of_ne_zero (Finset.mem_erase.mp hq).1) (fun i => (hn i).1) hd band hBand₀ hEnergy w hE hw p
    (C := C₀) (by positivity)
  have hLongCap := hLong (by simpa only [hQeq] using hCap)
  have hCoeff (i : Fin j) (ω : Ω) :
      (torusParametrixPolynomial (M+1) (torusSectorResolvent (m i) ha₀ (hDen i))
        (torusPotentialPolynomial (torusMultiplication ((g:ℂ) • A ω)) U
          (fun q => algebraMap ℂ (PhysicalTorusOperator L) (B₀ i q)))).coeff (d i) = F i ω := by
    have h := torusSectorNormalizedParametrix_coeff_cutoff A hAM hMom g (m i) ω (hn i).2
      (show N ≤ M from by dsimp [M]; omega)
    have hG := torusSectorMassResolvent_eq ⟨u i,hu i,huRe i,hm₀ i⟩ ha₀ (hDen i)
    have hQ := torusSectorBarePolynomial_eq_ray A hAM hMom M g (hu i) (huRe i) (hm₀ i)
    simpa only [d,F,b,torusSectorMassParametrix,hG,U,B₀,hQ] using h.symm
  refine (by simpa only [hCoeff,Z,Y] using hLongCap : ‖uvOrderedCumulant P
    (fun i => numericalBandObservation L band (w i) (Z i))‖ ≤ _).trans ?_
  have hCard := hBand L hL band hSupp
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCard _) (by positivity)).trans_eq ?_
  dsimp only [C,C₀,R]
  ring

set_option maxHeartbeats 4200000 in
theorem torusActualCenteredBandCumulant_uniform {p : ℕ} (hp : 2 ≤ p)
    {ρ γ δ c a₀ ν : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀)
    (hδSmall : 2*δ*(Real.exp (2*γ/a₀))^2 ≤ c/2) (hν : 2 < ν)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ {j : ℕ}, 2 ≤ j → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      (hM : Measurable (torusRealMollifier L (realMollifierDilation4 ε φ)))
      (hB : ∀ a, |torusRealMollifier L (realMollifierDilation4 ε φ) a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVer : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ n : ℕ, Integrable (fun ω => (1+‖A ω‖)^n) P)
      (u m : Fin j → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huS : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      {coupling : ℝ}, coupling ≠ 0 → |coupling| ≤ Λ →
      let ℓ := -Real.log ε
      let N := 2*⌊ℓ⌋₊+1
      let M := 2*N+1
      let g := coupling / Real.sqrt ℓ
      ∀ (n : Fin j → ℕ), (∀ i, 0 < n i ∧ n i ≤ N) → (∑ i, n i) ≤ M →
      ∀ (band : Finset (Grid 4)), band.Nonempty →
      (∀ k ∈ band, ∀ d, |gridPoint (2*Real.pi/L) k d| ≤ D) →
      ∀ (w : Fin j → (↥band × ↥band) → ℂ) {E : ℝ}, 0 ≤ E → (∀ i x, ‖w i x‖ ≤ E) →
      let b (i : Fin j) (q : ℕ) (z : ℂ) := (torusSectorBarePolynomial A hAM hMom N g z).coeff (2*q)
      let F (i : Fin j) (ω : Ω) := (torusSectorMassParametrix (N+1) (torusMultiplication ((g:ℂ) • A ω))
        ((range (N/2+1)).erase 0) (b i) (m i)).coeff (n i)
      let Y (i : Fin j) (k : ↥band × ↥band) (ω : Ω) := torusOperatorKernelCoeff (F i ω) k.1.1 (-k.2.1)
      let Z (i : Fin j) (k : ↥band × ↥band) (ω : Ω) := Y i k ω - ∫ w, Y i k w ∂P
      ‖uvOrderedCumulant P (fun i => numericalBandObservation L band (w i) (Z i))‖ ≤ C*E^j*(g^2)^(j-1) := by
  obtain ⟨Λ,hΛ,hRate⟩ := torusActualCenteredBandCumulant_uniform_allRadii (P := P) hp
    hρ hρ₁ hγ hδ hδ₁ hc hc₁ ha₀ hδSmall hν hφ hcφ
  exact ⟨Λ,hΛ,hRate hD⟩


end PAM4D
