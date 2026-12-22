import PAM4D.NumericalBandCumulant
import PAM4D.StochasticCumulantCentering

/-! Bounded Fourier tests of the centered physical mixed-mass coefficients. -/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => PhysicalTorusOperator L

omit [Fact (0 < L)] in
private theorem squareSum_periodicFrequency_neg (k : Grid 4) :
    squareSum (periodicFrequency L (-k)) = squareSum (periodicFrequency L k) := by
  have h : periodicFrequency L (-k) = -periodicFrequency L k := by ext i; simp [periodicFrequency,gridPoint]
  simp [squareSum,h]

set_option maxHeartbeats 1600000 in
theorem torusSectorNumericalCenteredBandCumulant_le {j M : ℕ} (hj : 2 ≤ j) (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) {Bφ : ℝ}
    (hφM : Measurable (torusRealMollifier L φ)) (hBφ : ∀ a, |torusRealMollifier L φ a| ≤ Bφ)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hBφ x))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    (u m : Fin j → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hDen : ∀ i (k : Grid 4), a₀ ≤ ‖m i + (squareSum (periodicFrequency L k) : ℂ)‖)
    {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hερ : ε ≤ ρ)
    (g : Fin j → ℂ) (S : Fin j → Finset ℕ) (B : Fin j → ℕ → ℂ) (hS : ∀ i q, q ∈ S i → 0 < q)
    {n : Fin j → Fin (M+1)} (hn₀ : ∀ i, 0 < (n i:ℕ)) (hn : n ∈ wilsonRetainedSlotDegrees (Fin j) M)
    (band : Finset (Grid 4)) (hBand : band.Nonempty) {D : ℝ}
    (hFreq : ∀ k ∈ band, squareSum (periodicFrequency L k) ≤ D)
    (w : Fin j → (↥band × ↥band) → ℂ) {E : ℝ} (hE : 0 ≤ E) (hw : ∀ i x, ‖w i x‖ ≤ E)
    (p : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    let b := wilsonSectorFullEnd ε ρ γ a
    let R := ρ*Real.exp (2*γ/a)
    let G (i : Fin j) : ℂ[X] := monomial 1 (g i)
    let Q (i : Fin j) := ∑ q ∈ S i, monomial (2*q) (B i q)
    let F (i : Fin j) (ω : Ω) := (torusParametrixPolynomial (M+1) (torusSectorResolvent (m i) ha₀ (hDen i))
      (torusPotentialPolynomial (torusMultiplication (g i • A ω)) (S i) (fun q => algebraMap ℂ Op (B i q)))).coeff (n i)
    let Y (i : Fin j) (k : ↥band × ↥band) (ω : Ω) := torusOperatorKernelCoeff (F i ω) k.1.1 (-k.2.1)
    let Z (i : Fin j) (k : ↥band × ↥band) (ω : Ω) := Y i k ω - ∫ w, Y i k w ∂P
    wilsonSectorLogArityCap (Ω := Ω) (V := Fin j) (P := P) (L := L)
      p u m hu huRe hm hε hδ ρ γ a G Q M A j b ≤ ENNReal.ofReal C →
    ‖uvOrderedCumulant P (fun i => numericalBandObservation L band (w i) (Z i))‖ ≤
      (L⁻¹^4*(band.card:ℝ))^(2*j-1) * (E^j*((a₀⁻¹^2)^j*(R^(2*(j:ℝ)-4)*C)*Real.exp (δ*R^2*(2*j*D)))) := by
  intro b R G Q F Y Z hCap
  have hj₀ : 0 < j := by omega
  let e : Fin j × Bool := (⟨0,hj₀⟩,false)
  have hnM (i : Fin j) : (n i:ℕ) ≤ M := Nat.lt_succ_iff.mp (n i).isLt
  have hG (i : Fin j) : VanishesBelow 1 (G i) := fun d hd => coeff_monomial_of_ne _ (by omega)
  have hQ (i : Fin j) : VanishesBelow 2 (Q i) := by
    intro d hd
    dsimp only [Q]
    rw [finset_sum_coeff]
    exact sum_eq_zero fun q hq => coeff_monomial_of_ne _ (by have := hS i q hq; omega)
  let H (ω : Ω) := 1+‖A ω‖
  let 𝒜 := momentEnvelopeAlgebra H (fun ω => le_add_of_nonneg_right (norm_nonneg (A ω)))
  let K (i : Fin j) := torusContinuousSectorResolvent (L := L) (m i)
  have hExpand (i : Fin j) (x : ↥band × ↥band) (ω : Ω) :
      Y i x ω = ((torusFreeResolventSymbol L (m i) x.1.1 * torusFreeResolventSymbol L (m i) (-x.2.1)) *
        ((L⁻¹^4:ℝ):ℂ)) * wilsonOperatorFourierObservation
        (wilsonVertexOnGreen (K i) (G i) (Q i) M (n i) (A ω)) x.1.1 x.2.1 := by
    simpa only [neg_neg] using torusSectorParametrix_terminalFourier M (n i) (hn₀ i)
      (hu i) (huRe i) (hm i) ha₀ (hDen i) (A ω) (g i) (S i) (B i) x.1.1 (-x.2.1)
  have hY (i : Fin j) (x : ↥band × ↥band) : Y i x ∈ 𝒜 := by
    let c := (torusFreeResolventSymbol L (m i) x.1.1 * torusFreeResolventSymbol L (m i) (-x.2.1)) * ((L⁻¹^4:ℝ):ℂ)
    let f (ω : Ω) := wilsonOperatorFourierObservation
      (wilsonVertexOnGreen (K i) (G i) (Q i) M (n i) (A ω)) x.1.1 x.2.1
    have hEq : Y i x = (algebraMap ℂ (Ω → ℂ) c)*f := funext (hExpand i x)
    rw [hEq]
    exact 𝒜.mul_mem (𝒜.algebraMap_mem _) (wilsonOperatorFourierObservation_envelope (K i) (G i) (Q i)
      (hnM i) A hAM x.1.1 x.2.1)
  have hZ (i : Fin j) (x : ↥band × ↥band) : Z i x ∈ 𝒜 :=
    𝒜.sub_mem (hY i x) (𝒜.algebraMap_mem _)
  have hCen (f : Fin j → ↥band × ↥band) : uvOrderedCumulant P (fun i => Z i (f i)) =
      uvOrderedCumulant P (fun i => Y i (f i)) := by
    refine uvOrderedCumulant_sub_const (by simpa only [Fintype.card_fin] using hj) _ _ (fun η p' d => ?_)
    apply momentEnveloped_integrable hMom
    let B₀ (i : UVDependentBlock p' d) : Ω → ℂ :=
      if η i.1 then Y i.1 (f i.1) else fun _ => -(∫ ω, Y i.1 (f i.1) ω ∂P)
    have hProd : (∏ i, B₀ i) ∈ 𝒜 := 𝒜.prod_mem (fun i _ => by
      dsimp only [B₀]
      split_ifs <;> first | exact hY i.1 (f i.1) | exact 𝒜.algebraMap_mem _)
    have hEq : (fun ω => ∏ i : UVDependentBlock p' d, if η i.1 then Y i.1 (f i.1) ω
        else -(∫ w, Y i.1 (f i.1) w ∂P)) = ∏ i, B₀ i := by
      funext ω
      rw [Finset.prod_apply]
      exact Finset.prod_congr rfl fun i _ => by dsimp [B₀]; split_ifs <;> rfl
    rw [hEq]
    exact hProd
  have hStat : ∀ x z, (wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q
      (fun _ => M) (fun i => (n i:ℕ)) A b) (fun i => x+z i) =
      (wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q
        (fun _ => M) (fun i => (n i:ℕ)) A b) z :=
    wilsonSectorLogEndpointDensity_terminal_stationary hL W hφ hcφ hφM hBφ ξ hξ hVer A hA hAM hMom
      u m hu huRe hm hε hδ hρ hγ ha hερ hG hQ (fun _ => M) (fun i => (n i:ℕ)) hnM e.1
  let C₀ := (a₀⁻¹^2)^j*(R^(2*(j:ℝ)-4)*C)*Real.exp (δ*R^2*(2*j*D))
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀,R]; positivity
  refine numericalBandObservation_cumulant_le hj₀ band hBand (zero_lt_one.trans_le hL) w Z
    (fun f p' d => ?_) hC₀ hE hw (fun f hf => ?_) (fun f => ?_)
  · apply momentEnveloped_integrable hMom
    have hProd : (∏ i : UVDependentBlock p' d, Z i.1 (f i.1)) ∈ 𝒜 :=
      𝒜.prod_mem (fun i _ => hZ i.1 (f i.1))
    have hEq : (fun ω => ∏ i : UVDependentBlock p' d, Z i.1 (f i.1) ω) = ∏ i : UVDependentBlock p' d, Z i.1 (f i.1) := by
      funext ω
      exact (Finset.prod_apply _ _ _).symm
    rw [hEq]
    exact hProd
  · rw [hCen f]
    let k (i : Fin j) : Grid 4 := (f i).1
    let l (i : Fin j) : Grid 4 := (f i).2
    have hMomNe : (∑ e, wilsonExteriorFourierModes k l e) ≠ 0 := by
      simpa only [wilsonExteriorFourierModes,Fintype.sum_prod_type,Fintype.sum_bool,k,l,if_true,if_false,
        Bool.false_eq_true,Bool.true_eq,add_comm] using hf
    have h0 := wilsonSectorTerminalFourierCumulant_eq_zero_of_momentum_ne_zero u m hu huRe hm hε hδ
      (a := a) (ρ := ρ) (γ := γ) G Q (fun _ => M) (fun i => (n i:ℕ)) hnM A hAM hMom k l hMomNe hStat
    have hFact : (fun i => Y i (f i)) = fun i ω =>
        ((torusFreeResolventSymbol L (m i) (k i) * torusFreeResolventSymbol L (m i) (-l i)) * ((L⁻¹^4:ℝ):ℂ)) *
          wilsonOperatorFourierObservation (wilsonVertexOnGreen (K i) (G i) (Q i) M (n i) (A ω)) (k i) (l i) :=
      funext fun i => funext (hExpand i (f i))
    rw [hFact,uvOrderedCumulant_mul_slots]
    rw [h0,mul_zero]
  · rw [hCen f]
    let k (i : Fin j) : Grid 4 := (f i).1
    let l (i : Fin j) : Grid 4 := -((f i).2 : Grid 4)
    have hMode := torusSectorNumericalFourierCumulant_le_terminalCap e hL W hφ hcφ hφM hBφ ξ hξ hVer
      A hA hAM hMom u m hu huRe hm ha₀ hDen hε hδ hρ hγ ha hερ g S B hS hn₀ hn k l p hC hCap
    refine hMode.trans (wilsonSectorFourierFactor_uniform_with_volume hj (zero_lt_one.trans_le hL) m ha₀ hDen
      k l hC (fun i => hFreq (f i).1.1 (f i).1.2) (fun i => ?_) hε hρ hγ.le hδ.le ha)
    rw [show l i = -((f i).2 : Grid 4) from rfl,squareSum_periodicFrequency_neg]
    exact hFreq (f i).2.1 (f i).2.2

end PAM4D
