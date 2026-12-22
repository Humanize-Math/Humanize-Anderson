import PAM4D.WilsonSectorTerminalRegularity
import PAM4D.SectorTerminalNumericalMode
import PAM4D.WilsonSectorArityCap

/-! Mixed-sector Fourier cumulants at the terminal clock, with the
physical Haar normalization for every numerical matrix element. -/

open Filter Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => PhysicalTorusOperator L

def wilsonExteriorHeatProduct (L t : ℝ) (k l : V → Grid 4) : ℂ :=
  ∏ i, wilsonExteriorHeatMultiplier L t (k i) * wilsonExteriorHeatMultiplier L t (l i)

theorem wilsonExteriorHeatProduct_ne_zero (L t : ℝ) (k l : V → Grid 4) :
    wilsonExteriorHeatProduct L t k l ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => mul_ne_zero
    (wilsonExteriorHeatMultiplier_ne_zero _ _ _) (wilsonExteriorHeatMultiplier_ne_zero _ _ _))

theorem wilsonExteriorHeatProduct_inv_norm (L t : ℝ) (k l : V → Grid 4) :
    ‖wilsonExteriorHeatProduct L t k l‖⁻¹ = Real.exp (t *
      ∑ i, (squareSum (periodicFrequency L (k i)) + squareSum (periodicFrequency L (l i)))) := by
  rw [wilsonExteriorHeatProduct,norm_prod]
  simp only [norm_mul,wilsonExteriorHeatMultiplier,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,← Real.exp_add]
  rw [← Real.exp_sum,← Real.exp_neg]
  congr 1
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem wilsonSectorTerminalFourierCumulant_test
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (k l : V → Grid 4) :
    let b := wilsonSectorFullEnd ε ρ γ a
    let r := wilsonLogRadius ε b
    let D := wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A b
    let Y (i : V) (ω : Ω) := wilsonOperatorFourierObservation
      (wilsonVertexOnGreen (torusContinuousSectorResolvent (m i)) (G i) (Q i) (M i) (n i) (A ω)) (k i) (l i)
    stationaryEndpointFourier (wilsonExteriorFourierModes k l) D =
      wilsonExteriorHeatProduct L (δ*r^2) k l * uvOrderedCumulant P Y := by
  intro b r D Y
  have hr : 0 < r := wilsonLogRadius_pos hε b
  have ht : 0 < δ*r^2 := mul_pos hδ (sq_pos_of_pos hr)
  unfold D b
  rw [wilsonSectorLogEndpointDensity_terminal u m hu huRe hm hε hδ ρ γ a]
  exact wilsonEndpointCumulantOnGreen_fourier_test (P := P) (fun i _ => torusContinuousSectorResolvent (m i))
    G Q M n hn ht A hAM hMom _ k l

theorem wilsonSectorTerminalFourierCumulant_eq_zero_of_momentum_ne_zero
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (k l : V → Grid 4)
    (hFreq : ∑ i, wilsonExteriorFourierModes k l i ≠ 0) :
    let b := wilsonSectorFullEnd ε ρ γ a
    let D := wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A b
    let Y (i : V) (ω : Ω) := wilsonOperatorFourierObservation
      (wilsonVertexOnGreen (torusContinuousSectorResolvent (m i)) (G i) (Q i) (M i) (n i) (A ω)) (k i) (l i)
    (∀ x z, D (fun i => x+z i) = D z) → uvOrderedCumulant P Y = 0 := by
  intro b D Y hD
  have h := stationaryEndpointFourier_eq_zero (wilsonExteriorFourierModes k l) D hD hFreq
  rw [wilsonSectorTerminalFourierCumulant_test u m hu huRe hm hε hδ G Q M n hn A hAM hMom k l] at h
  exact (mul_eq_zero.mp h).resolve_left (wilsonExteriorHeatProduct_ne_zero _ _ _ _)

set_option maxHeartbeats 850000 in
theorem wilsonSectorTerminalFourierCumulant_le
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    (k l : V → Grid 4) (e : V × Bool) (p : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    let b := wilsonSectorFullEnd ε ρ γ a
    let r := wilsonLogRadius ε b
    let D := wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A b
    let Y (i : V) (ω : Ω) := wilsonOperatorFourierObservation
      (wilsonVertexOnGreen (torusContinuousSectorResolvent (m i)) (G i) (Q i) (M i) (n i) (A ω)) (k i) (l i)
    Continuous D → (∀ x z, D (fun i => x+z i) = D z) → endpointAnchoredNorm r p D ≤ ENNReal.ofReal C →
    ‖uvOrderedCumulant P Y‖ ≤ L^4*C * ‖wilsonExteriorHeatProduct L (δ*r^2) k l‖⁻¹ := by
  intro b r D Y hD hStat hCap
  have hr : 0 < r := wilsonLogRadius_pos hε b
  have hTest : stationaryEndpointFourier (wilsonExteriorFourierModes k l) D =
      wilsonExteriorHeatProduct L (δ*r^2) k l * uvOrderedCumulant P Y :=
    wilsonSectorTerminalFourierCumulant_test u m hu huRe hm hε hδ G Q M n hn A hAM hMom k l
  have h := stationaryEndpointFourier_norm_le (wilsonExteriorFourierModes k l) D hD.measurable
    (hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hStat e r
  have hL₀ : 0 ≤ L^4 := by positivity
  have h' : ‖stationaryEndpointFourier (wilsonExteriorFourierModes k l) D‖ ≤ C*L^4 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hL₀),ENNReal.ofReal_mul hC]
    exact h.trans (mul_le_mul_right' ((endpointAnchoredNorm_drop_weight hr p D).trans hCap) _)
  rw [hTest,norm_mul] at h'
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (norm_pos_iff.mpr (wilsonExteriorHeatProduct_ne_zero L (δ*r^2) k l))).mpr
  exact le_trans (le_of_eq (mul_comm _ _)) (h'.trans_eq (mul_comm _ _))

set_option maxHeartbeats 850000 in
theorem torusSectorNumericalFourierCumulant_le
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hDen : ∀ i (k : Grid 4), a₀ ≤ ‖m i + (squareSum (periodicFrequency L k) : ℂ)‖)
    {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (g : V → ℂ) (S : V → Finset ℕ) (B : V → ℕ → ℂ) (M n : V → ℕ)
    (hn₀ : ∀ i, 0 < n i) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    (k l : V → Grid 4) (e : V × Bool) (p : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    let b := wilsonSectorFullEnd ε ρ γ a
    let r := wilsonLogRadius ε b
    let G (i : V) : ℂ[X] := monomial 1 (g i)
    let Q (i : V) := ∑ q ∈ S i, monomial (2*q) (B i q)
    let D := wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A b
    let F (i : V) (ω : Ω) := (torusParametrixPolynomial (M i+1) (torusSectorResolvent (m i) ha₀ (hDen i))
      (torusPotentialPolynomial (torusMultiplication (g i • A ω)) (S i) (fun q => algebraMap ℂ Op (B i q)))).coeff (n i)
    let w (i : V) := torusFreeResolventSymbol L (m i) (k i) * torusFreeResolventSymbol L (m i) (l i)
    Continuous D → (∀ x z, D (fun i => x+z i) = D z) → endpointAnchoredNorm r p D ≤ ENNReal.ofReal C →
    ‖uvOrderedCumulant P (fun i ω => torusOperatorKernelCoeff (F i ω) (k i) (l i))‖ ≤
      (∏ i, ‖w i‖) * L⁻¹^(4*(Fintype.card V-1)) * C *
        ‖wilsonExteriorHeatProduct L (δ*r^2) k (fun i => -l i)‖⁻¹ := by
  intro b r G Q D F w hD hStat hCap
  let Y (i : V) (ω : Ω) := wilsonOperatorFourierObservation
    (wilsonVertexOnGreen (torusContinuousSectorResolvent (m i)) (G i) (Q i) (M i) (n i) (A ω)) (k i) (-l i)
  have hF (i : V) (ω : Ω) : torusOperatorKernelCoeff (F i ω) (k i) (l i) =
      (w i * ((L⁻¹^4 : ℝ):ℂ)) * Y i ω :=
    torusSectorParametrix_terminalFourier (M i) (n i) (hn₀ i) (hu i) (huRe i) (hm i) ha₀ (hDen i)
      (A ω) (g i) (S i) (B i) (k i) (l i)
  have h := wilsonSectorTerminalFourierCumulant_le (P := P) u m hu huRe hm hε hδ G Q M n hn A hAM hMom
    k (fun i => -l i) e p hC hD hStat hCap
  have hL : 0 < L := Fact.out
  have hProduct : (∏ i, ‖w i * ((L⁻¹^4:ℝ):ℂ)‖) = (∏ i, ‖w i‖) * (L⁻¹^4)^(Fintype.card V) := by
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ L⁻¹^4 by positivity),Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ]
  haveI : Nonempty V := ⟨e.1⟩
  have hCard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hPow : (L⁻¹^4)^(Fintype.card V) * L^4 = L⁻¹^(4*(Fintype.card V-1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hCard,pow_succ]
    rw [mul_assoc,← mul_pow,inv_mul_cancel₀ hL.ne',one_pow,mul_one,pow_mul]
  simp_rw [hF]
  rw [uvOrderedCumulant_mul_slots,norm_mul,norm_prod,hProduct]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [show (∏ i, ‖w i‖) * (L⁻¹^4)^(Fintype.card V) *
        (L^4*C*‖wilsonExteriorHeatProduct L (δ*r^2) k (fun i => -l i)‖⁻¹) =
      (∏ i, ‖w i‖) * ((L⁻¹^4)^(Fintype.card V)*L^4) * C *
        ‖wilsonExteriorHeatProduct L (δ*r^2) k (fun i => -l i)‖⁻¹ by ring,hPow]

set_option maxHeartbeats 1300000 in
theorem torusSectorNumericalFourierCumulant_le_terminalCap {j M : ℕ} (e : Fin j × Bool)
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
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
    (k l : Fin j → Grid 4) (p : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    let b := wilsonSectorFullEnd ε ρ γ a
    let r := wilsonLogRadius ε b
    let G (i : Fin j) : ℂ[X] := monomial 1 (g i)
    let Q (i : Fin j) := ∑ q ∈ S i, monomial (2*q) (B i q)
    let F (i : Fin j) (ω : Ω) := (torusParametrixPolynomial (M+1) (torusSectorResolvent (m i) ha₀ (hDen i))
      (torusPotentialPolynomial (torusMultiplication (g i • A ω)) (S i) (fun q => algebraMap ℂ Op (B i q)))).coeff (n i)
    let w (i : Fin j) := torusFreeResolventSymbol L (m i) (k i) * torusFreeResolventSymbol L (m i) (l i)
    wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a G Q M A j b ≤ ENNReal.ofReal C →
    ‖uvOrderedCumulant P (fun i ω => torusOperatorKernelCoeff (F i ω) (k i) (l i))‖ ≤
      (∏ i, ‖w i‖) * L⁻¹^(4*(j-1)) * (r^(2*(j:ℝ)-4)*C) *
        ‖wilsonExteriorHeatProduct L (δ*r^2) k (fun i => -l i)‖⁻¹ := by
  intro b r G Q F w hCap
  let D := wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q (fun _ => M) (fun i => (n i:ℕ)) A b
  have hr : 0 < r := wilsonLogRadius_pos hε b
  have hnM (i : Fin j) : (n i:ℕ) ≤ M := Nat.lt_succ_iff.mp (n i).isLt
  have hD : Continuous D := wilsonSectorLogEndpointDensity_terminal_continuous u m hu huRe hm hε hδ hρ hγ ha hερ
    G Q (fun _ => M) (fun i => (n i:ℕ)) hnM A hAM hMom
  have hG (i : Fin j) : VanishesBelow 1 (G i) := by intro d hd; exact coeff_monomial_of_ne _ (by omega)
  have hQ (i : Fin j) : VanishesBelow 2 (Q i) := by
    intro d hd
    unfold Q
    rw [finset_sum_coeff]
    apply sum_eq_zero
    intro q hq
    exact coeff_monomial_of_ne _ (by have := hS i q hq; omega)
  have hStat (x : T) (z : Fin j × Bool → T) : D (fun i => x+z i) = D z :=
    wilsonSectorLogEndpointDensity_terminal_stationary hL W hφ hcφ hφM hBφ ξ hξ hVer A hA hAM hMom
      u m hu huRe hm hε hδ hρ hγ ha hερ hG hQ (fun _ => M) (fun i => (n i:ℕ)) hnM e.1 x z
  have hDcap := wilsonSectorLogArityCap_bounds_finDegree p M u m hu huRe hm hε hδ ρ γ a b G Q A hn hC hCap
  simpa only [Fintype.card_fin] using torusSectorNumericalFourierCumulant_le (P := P) u m hu huRe hm ha₀ hDen
    hε hδ g S B (fun _ => M) (fun i => (n i:ℕ)) hn₀ hnM A hAM hMom k l e p (C := r^(2*(j:ℝ)-4)*C)
    (by positivity) hD hStat hDcap

theorem wilsonSectorLogRadius_terminal_eq {ε ρ γ a : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (ha : 0 < a) :
    wilsonLogRadius ε (wilsonSectorFullEnd ε ρ γ a) =
      ρ * Real.exp ((2*γ/a) * Real.exp (-a*ρ^2/2)) := by
  rw [wilsonLogRadius,wilsonSectorFullEnd_eq ha,Real.exp_add,wilsonShortEnd,Real.exp_log (div_pos hρ hε)]
  rw [← mul_assoc,mul_div_cancel₀ _ hε.ne']

omit [Fact (0 < L)] in
theorem wilsonSectorFourierFactor_uniform_with_volume {j : ℕ} (hj : 2 ≤ j) (hL : 0 < L)
    (m : Fin j → ℂ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hDen : ∀ i (k : Grid 4), a₀ ≤ ‖m i + (squareSum (periodicFrequency L k) : ℂ)‖)
    (k l : Fin j → Grid 4) {B C ε ρ γ δ a : ℝ} (hC : 0 ≤ C)
    (hk : ∀ i, squareSum (periodicFrequency L (k i)) ≤ B)
    (hl : ∀ i, squareSum (periodicFrequency L (l i)) ≤ B)
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : 0 < a) :
    let b := wilsonSectorFullEnd ε ρ γ a
    let r := wilsonLogRadius ε b
    let R := ρ*Real.exp (2*γ/a)
    let w (i : Fin j) := torusFreeResolventSymbol L (m i) (k i) * torusFreeResolventSymbol L (m i) (l i)
    (∏ i, ‖w i‖) * L⁻¹^(4*(j-1)) * (r^(2*(j:ℝ)-4)*C) *
        ‖wilsonExteriorHeatProduct L (δ*r^2) k (fun i => -l i)‖⁻¹ ≤
      L⁻¹^(4*(j-1))*((a₀⁻¹^2)^j * (R^(2*(j:ℝ)-4)*C) * Real.exp (δ*R^2*(2*j*B))) := by
  intro b r R w
  have hr : 0 < r := wilsonLogRadius_pos hε b
  have hR : r ≤ R := by
    dsimp only [r,b,R]
    rw [wilsonSectorLogRadius_terminal_eq hε hρ ha]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hρ.le
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
      have h := mul_nonneg ha.le (sq_nonneg ρ); linarith))
  have hρ' : 0 ≤ (2*(j:ℝ)-4) := by exact_mod_cast (show (0:ℤ) ≤ 2*(j:ℤ)-4 by omega)
  have hWeight : (∏ i, ‖w i‖) ≤ (a₀⁻¹^2)^j := by
    calc
      _ ≤ ∏ _ : Fin j, a₀⁻¹^2 := by
        apply prod_le_prod (fun _ _ => norm_nonneg _)
        intro i _
        simp only [w,torusFreeResolventSymbol,norm_mul,norm_inv,pow_two]
        exact mul_le_mul (inv_anti₀ ha₀ (hDen i (k i))) (inv_anti₀ ha₀ (hDen i (l i)))
          (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr ha₀.le)
      _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]
  have hNorm : r^(2*(j:ℝ)-4)*C ≤ R^(2*(j:ℝ)-4)*C :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le hR hρ') hC
  have hNeg (i : Fin j) : squareSum (periodicFrequency L (-l i)) = squareSum (periodicFrequency L (l i)) := by
    have h : periodicFrequency L (-l i) = -periodicFrequency L (l i) := by
      ext q
      simp [periodicFrequency,gridPoint]
    simp [squareSum,h]
  have hFreq : (∑ i, (squareSum (periodicFrequency L (k i)) + squareSum (periodicFrequency L (l i)))) ≤ 2*j*B := by
    calc
      _ ≤ ∑ _ : Fin j, (B+B) := sum_le_sum fun i _ => add_le_add (hk i) (hl i)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have hExp : ‖wilsonExteriorHeatProduct L (δ*r^2) k (fun i => -l i)‖⁻¹ ≤ Real.exp (δ*R^2*(2*j*B)) := by
    rw [wilsonExteriorHeatProduct_inv_norm]
    simp only [hNeg]
    exact Real.exp_le_exp.mpr (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hR _) hδ)
      hFreq (sum_nonneg fun _ _ => by unfold squareSum; positivity) (by positivity))
  calc
    _ ≤ (a₀⁻¹^2)^j * L⁻¹^(4*(j-1)) * (R^(2*(j:ℝ)-4)*C) * Real.exp (δ*R^2*(2*j*B)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hWeight (by positivity)) hNorm (by positivity)
        (by positivity)) hExp (by positivity) (by positivity)
    _ = _ := by ring

omit [Fact (0 < L)] in
theorem wilsonSectorFourierFactor_uniform {j : ℕ} (hj : 2 ≤ j) (hL : 1 ≤ L)
    (m : Fin j → ℂ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hDen : ∀ i (k : Grid 4), a₀ ≤ ‖m i + (squareSum (periodicFrequency L k) : ℂ)‖)
    (k l : Fin j → Grid 4) {B C ε ρ γ δ a : ℝ} (hC : 0 ≤ C)
    (hk : ∀ i, squareSum (periodicFrequency L (k i)) ≤ B)
    (hl : ∀ i, squareSum (periodicFrequency L (l i)) ≤ B)
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : 0 < a) :
    let b := wilsonSectorFullEnd ε ρ γ a
    let r := wilsonLogRadius ε b
    let R := ρ*Real.exp (2*γ/a)
    let w (i : Fin j) := torusFreeResolventSymbol L (m i) (k i) * torusFreeResolventSymbol L (m i) (l i)
    (∏ i, ‖w i‖) * L⁻¹^(4*(j-1)) * (r^(2*(j:ℝ)-4)*C) *
        ‖wilsonExteriorHeatProduct L (δ*r^2) k (fun i => -l i)‖⁻¹ ≤
      (a₀⁻¹^2)^j * (R^(2*(j:ℝ)-4)*C) * Real.exp (δ*R^2*(2*j*B)) := by
  intro b r R w
  have hV := wilsonSectorFourierFactor_uniform_with_volume hj (zero_lt_one.trans_le hL) m ha₀ hDen
    k l hC hk hl hε hρ hγ hδ ha
  refine hV.trans ?_
  have hPeriod : L⁻¹^(4*(j-1)) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
  exact mul_le_of_le_one_left (by positivity) hPeriod

omit [IsProbabilityMeasure P] in
theorem norm_normalizedFourierCumulant_le {j : ℕ} (hj : 2 ≤ j) {g B : ℝ} (hg : g ≠ 0)
    (Y : Fin j → Ω → ℂ) (hY : ‖uvOrderedCumulant P Y‖ ≤ B*(g^2)^(j-1)) :
    ‖uvOrderedCumulant P (fun i ω => (g⁻¹:ℝ) • Y i ω)‖ ≤ B*|g|^(j-2) := by
  have hag : |g| ≠ 0 := abs_ne_zero.mpr hg
  have hpow : j+(j-2) = 2*(j-1) := by omega
  have hScale : (|g|⁻¹)^j * (g^2)^(j-1) = |g|^(j-2) := by
    rw [← sq_abs,← pow_mul,← hpow,pow_add,inv_pow,← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hag),one_mul]
  simp only [Complex.real_smul,uvOrderedCumulant_mul_slots,prod_const,card_univ,Fintype.card_fin,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_inv]
  exact (mul_le_mul_of_nonneg_left hY (by positivity)).trans_eq (by rw [mul_left_comm,hScale])

omit [IsProbabilityMeasure P] in
theorem tendsto_normalizedFourierCumulant_zero {ι : Type*} {f : Filter ι} {j : ℕ} (hj : 3 ≤ j)
    {g : ι → ℝ} (hg : Tendsto g f (𝓝 0)) (hg₀ : ∀ᶠ i in f, g i ≠ 0) (Y : ι → Fin j → Ω → ℂ) {B : ℝ}
    (hY : ∀ᶠ i in f, ‖uvOrderedCumulant P (Y i)‖ ≤ B*(g i^2)^(j-1)) :
    Tendsto (fun i => uvOrderedCumulant P (fun k ω => (g i)⁻¹ • Y i k ω)) f (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun i => B*|g i|^(j-2)) (.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hg₀,hY] with i hi hYi
    exact norm_normalizedFourierCumulant_le (by omega) hi (Y i) hYi
  · have hJ : j-2 ≠ 0 := by omega
    simpa only [abs_zero,zero_pow hJ,mul_zero] using ((hg.abs.pow (j-2)).const_mul B)

end PAM4D
