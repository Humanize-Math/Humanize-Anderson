import FixedMass.PhysicalInverseLocalReference
import FixedMass.PhysicalInverseLocalPartition

/-! Deterministic local resolvent transfer with nested smooth cutoffs. -/

open Function MeasureTheory PAM4D Submodule
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Geometric cutoff data in the proof of v9, Lemma 10.1. The
comparison cutoff is one outside the local region, while the two testing
cutoffs have support inside that region. -/
structure LocalTransferGeometry (r K : ℝ) where
  region : Set UnitTorus
  region_measurable : MeasurableSet region
  d : C(UnitTorus, ℝ)
  d_le_one : ∀ x, d x ≤ 1
  d_off : ∀ x ∉ region, d x = 0
  χ : C(UnitTorus, ℂ)
  ζ : C(UnitTorus, ℂ)
  θ : C(UnitTorus, ℂ)
  χ_smooth : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))
  ζ_smooth : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x))
  θ_smooth : ContDiff ℝ ∞ (fun x => θ (torusProjection4 1 x))
  χ_real : ∀ x, conj (χ x) = χ x
  ζ_real : ∀ x, conj (ζ x) = ζ x
  θ_real : ∀ x, conj (θ x) = θ x
  χ_le_one : ∀ x, ‖χ x‖ ≤ 1
  χ_defect : ∀ x, ‖χ x - 1‖ ≤ Real.sqrt (d x)
  ζ_weight : ∀ x, ‖ζ x‖ ≤ Real.sqrt (d x)
  θ_weight : ∀ x, ‖θ x‖ ≤ Real.sqrt (d x)
  χ_derivative : ∀ j x, ‖unitCutoffJet χ j 1 x‖ ≤ K / r
  ζ_derivative : ∀ j x, ‖unitCutoffJet ζ j 1 x‖ ≤ (K / r) * Real.sqrt (d x)
  θ_derivative : ∀ j x, ‖unitCutoffJet θ j 1 x‖ ≤ (K / r) * Real.sqrt (d x)
  source_plateau : ∀ x, χ x ≠ 1 → ζ x = 1
  annular_plateau : ∀ j x, unitCutoffJet χ j 1 x ≠ 0 ∨ unitCutoffJet χ j 2 x ≠ 0 →
    ζ x = 1 ∧ θ x = 1 ∧ unitCutoffJet θ j 1 x = 0

/-- Constants only depend on the rescaled lower form and cutoff bounds. -/
def localTransferConstant (L K : ℝ) : ℝ :=
  let Cχ := 2 * Real.sqrt (1 + 2 * K ^ 2)
  let Cref := Real.sqrt (1 + L + 4 * K ^ 2)
  let Cdual := 1 + 2 * Cχ * Cref
  let C := 1 + Cdual + Cdual * Cχ * Cref + L + 4 * K ^ 2
  2 * (1 + C + 2 * C ^ 3)

set_option maxHeartbeats 1500000 in
theorem norm_physical_localDamped_pair_sub_le
    (m : ℝ) (hm : 0 < m) (V V' : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    (hV' : ∀ x y, ⟪V' x,y⟫_ℂ = ⟪x,V' y⟫_ℂ)
    (hComm : ∀ (ζ : C(UnitTorus, ℂ)) x, V (torusMultiplication ζ x) = torusMultiplication ζ (V x))
    (hComm' : ∀ (ζ : C(UnitTorus, ℂ)) x, V' (torusMultiplication ζ x) = torusMultiplication ζ (V' x))
    (hV'Real : ∀ x, unitTorusL2Conjugation (V' x) = V' (unitTorusL2Conjugation x))
    {r L K σ a : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hσ : 0 < σ) (ha : 0 < a) (ha₁ : a ≤ 1) (G : LocalTransferGeometry r K)
    (hAgreeχ : ∀ x, V' (torusMultiplication G.χ x) = V (torusMultiplication G.χ x))
    (hAgreeθ : ∀ x, V' (torusMultiplication G.θ x) = V (torusMultiplication G.θ x))
    (hPos : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤ r ^ 2 *
      (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (V + ((L / r ^ 2 : ℝ) : ℂ) • 1) u⟫_ℂ).re)
    (hPos' : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤ r ^ 2 *
      (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (V' + ((L / r ^ 2 : ℝ) : ℂ) • 1) u⟫_ℂ).re)
    (f : UnitTorusL2) (hf : unitTorusL2Conjugation f = f) :
    let D := dampingSquareRoot G.d
    let Ry := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ (a / r ^ 2) D)
    let Ry' := boundedPerturbedDomainInverse m hm (V' - Complex.I • localDamping σ (a / r ^ 2) D)
    let R₀ := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ 0 D)
    ‖⟪f,Ry' f - Ry f⟫_ℂ‖ ≤
      localTransferConstant L K * (r ^ 2)⁻¹ * a⁻¹ * localResolventEnergy G.region G.region_measurable r R₀ f := by
  dsimp only
  let D := dampingSquareRoot G.d
  let Q := localDamping σ (a / r ^ 2) D
  let A := boundedPerturbedDomainOperator m (V - Complex.I • Q)
  let A' := boundedPerturbedDomainOperator m (V' - Complex.I • Q)
  let R := boundedPerturbedDomainInverse m hm (V - Complex.I • Q)
  let R' := boundedPerturbedDomainInverse m hm (V' - Complex.I • Q)
  let R₀ := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ 0 D)
  let W : UnitTorusOperator := V + ((L / r ^ 2 : ℝ) : ℂ) • 1
  let W' : UnitTorusOperator := V' + ((L / r ^ 2 : ℝ) : ℂ) • 1
  let B := boundedPerturbedDomainOperator m W
  let B' := boundedPerturbedDomainOperator m W'
  let eχ := unitDomainCutoff G.χ G.χ_smooth
  let eζ := unitDomainCutoff G.ζ G.ζ_smooth
  let eθ := unitDomainCutoff G.θ G.θ_smooth
  have hD := dampingSquareRoot_inner_symmetric G.d
  have hη : 0 ≤ a / r ^ 2 := div_nonneg ha.le (sq_nonneg r)
  have hR : IsDomainInverse A R := isDomainInverse_localDamped m hm V _ hV hD hσ hη
  have hR' : IsDomainInverse A' R' := isDomainInverse_localDamped m hm V' _ hV' hD hσ hη
  let u : UnitTorusDomain := ⟨R f,hR.inDomain f⟩
  let v := eχ u
  let w₀ : UnitTorusDomain := ⟨R' f,hR'.inDomain f⟩
  let w := w₀ - v
  let p := f - A' v
  let N := ‖D (R f)‖ + r ^ 2 * ‖restrictedTorusL2 G.region G.region_measurable f‖
  let X := r * shiftedFormNorm B' (eζ w)
  let Cχ := 2 * Real.sqrt (1 + 2 * K ^ 2)
  let Cref := Real.sqrt (1 + L + 4 * K ^ 2)
  let Cdual := 1 + 2 * Cχ * Cref
  let C := 1 + Cdual + Cdual * Cχ * Cref + L + 4 * K ^ 2
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hX : 0 ≤ X := mul_nonneg hr.le (shiftedFormNorm_nonneg _ _)
  have hCχ : 0 ≤ Cχ := by dsimp only [Cχ]; positivity
  have hCref : 0 ≤ Cref := Real.sqrt_nonneg _
  have hCdual : 0 ≤ Cdual := by dsimp only [Cdual]; positivity
  have hCC : 0 ≤ Cdual * Cχ * Cref := by positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp only [C]; linarith only [hCdual, hCC, hL, sq_nonneg K]
  have hCdual' : Cdual ≤ C := by dsimp only [C]; linarith only [hCC, hL, sq_nonneg K]
  have hCC' : Cdual * Cχ * Cref ≤ C := by dsimp only [C]; linarith only [hCdual, hL, sq_nonneg K]
  have hCL : L + 4 * K ^ 2 ≤ C := by dsimp only [C]; linarith only [hCdual, hCC]
  have hWComm (ζ : C(UnitTorus, ℂ)) (x : UnitTorusL2) :
      W (torusMultiplication ζ x) = torusMultiplication ζ (W x) := by
    simp only [W, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_add, map_smul, hComm]
  have hWComm' (ζ : C(UnitTorus, ℂ)) (x : UnitTorusL2) :
      W' (torusMultiplication ζ x) = torusMultiplication ζ (W' x) := by
    simp only [W', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_add, map_smul, hComm']
  have hWSym (x y : UnitTorusL2) : ⟪W x,y⟫_ℂ = ⟪x,W y⟫_ℂ := by
    simp only [W, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hV]
  have hWSym' (x y : UnitTorusL2) : ⟪W' x,y⟫_ℂ = ⟪x,W' y⟫_ℂ := by
    simp only [W', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hV']
  have hWReal' (x : UnitTorusL2) : unitTorusL2Conjugation (W' x) = W' (unitTorusL2Conjugation x) := by
    simp only [W', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      map_add, unitTorusL2Conjugation_smul, Complex.conj_ofReal, hV'Real]
  have hAgreeWχ (x : UnitTorusL2) : W' (torusMultiplication G.χ x) = W (torusMultiplication G.χ x) := by
    simp only [W', W, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, hAgreeχ]
  have hAgreeWθ (x : UnitTorusL2) : W' (torusMultiplication G.θ x) = W (torusMultiplication G.θ x) := by
    simp only [W', W, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, hAgreeθ]
  have hχBound := scaled_physical_shiftedFormNorm_cutoff_le m W hWSym hWComm
    G.χ G.χ_smooth G.χ_real G.χ_le_one hr hK G.χ_derivative hPos
  have hχBound' := scaled_physical_shiftedFormNorm_cutoff_le m W' hWSym' hWComm'
    G.χ G.χ_smooth G.χ_real G.χ_le_one hr hK G.χ_derivative hPos'
  have hRef (ζ : C(UnitTorus, ℂ))
      (hζ : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x))) (hRζ : ∀ x, conj (ζ x) = ζ x)
      (hWeight : ∀ x, ‖ζ x‖ ≤ Real.sqrt (G.d x))
      (hDer : ∀ j x, ‖unitCutoffJet ζ j 1 x‖ ≤ (K / r) * Real.sqrt (G.d x)) :
      r * shiftedFormNorm B (unitDomainCutoff ζ hζ u) ≤ Cref * N := by
    have hOne (x : UnitTorus) : ‖ζ x‖ ≤ 1 := (hWeight x).trans
      (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (G.d_le_one x))
    have hOff (x : UnitTorus) (hx : x ∉ G.region) : ζ x = 0 := by
      have h := hWeight x
      rw [G.d_off x hx, Real.sqrt_zero] at h
      exact norm_le_zero_iff.mp h
    exact scaled_physical_localized_reference_form_le m V hV ζ hζ hRζ (hComm ζ) G.d σ
      (a / r ^ 2) hr hL hK hPos hWeight hOne hDer G.region_measurable hOff u f (hR.apply_inverse f)
  have hRefθ : r * shiftedFormNorm B' (eθ u) ≤ Cref * N := by
    rw [show shiftedFormNorm B' (eθ u) = shiftedFormNorm B (eθ u) from
      shiftedFormNorm_eq_of_cutoff_potentials_agree m W' W G.θ G.θ_smooth hAgreeWθ u]
    exact hRef G.θ G.θ_smooth G.θ_real G.θ_weight G.θ_derivative
  have hTest : r * shiftedFormNorm B' (eζ v) ≤ Cχ * Cref * N := by
    change r * shiftedFormNorm B' (unitDomainCutoff G.ζ G.ζ_smooth
      (unitDomainCutoff G.χ G.χ_smooth u)) ≤ _
    rw [unitDomainCutoff_commutes G.ζ G.χ G.ζ_smooth G.χ_smooth u,
      shiftedFormNorm_eq_of_cutoff_potentials_agree m W' W G.χ G.χ_smooth hAgreeWχ]
    calc
      _ ≤ r * (Cχ * shiftedFormNorm B (eζ u)) :=
        mul_le_mul_of_nonneg_left (hχBound (eζ u)) hr.le
      _ = Cχ * (r * shiftedFormNorm B (eζ u)) := by ring
      _ ≤ Cχ * (Cref * N) := mul_le_mul_of_nonneg_left
        (hRef G.ζ G.ζ_smooth G.ζ_real G.ζ_weight G.ζ_derivative) hCχ
      _ = _ := by ring
  have hU : A u = f := hR.apply_inverse f
  have hP : p = (f - torusMultiplication G.χ f) - cutoffCommutator m G.χ G.χ_smooth u := by
    have hQχ : Q (torusMultiplication G.χ (u : UnitTorusL2)) =
        torusMultiplication G.χ (Q (u : UnitTorusL2)) :=
      localDamping_commutes_torusMultiplication σ (a / r ^ 2) G.d G.χ (u : UnitTorusL2)
    dsimp only [p, A', v, eχ, cutoffCommutator]
    rw [← hU]
    simp only [A, boundedPerturbedDomainOperator_apply, unitDomainCutoff_coe,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hAgreeχ, hComm, map_add,
      map_sub, map_smul, hQχ]
    abel
  have hGeo (x : UnitTorus) (hx : G.ζ x ≠ 1) :
      G.χ x = 1 ∧ ∀ j, unitCutoffJet G.χ j 1 x = 0 ∧ unitCutoffJet G.χ j 2 x = 0 := by
    refine ⟨Classical.byContradiction (fun h => hx (G.source_plateau x h)), fun j => ⟨?_, ?_⟩⟩
    · exact Classical.byContradiction fun h => hx (G.annular_plateau j x (Or.inl h)).1
    · exact Classical.byContradiction fun h => hx (G.annular_plateau j x (Or.inr h)).1
  have hSupport : ∀ᵐ x ∂(volume : Measure UnitTorus), G.ζ x ≠ 1 → p x = 0 := by
    rw [hP]
    exact ae_localized_residual_support m G.χ G.ζ G.χ_smooth u f hGeo
  have hPC (x : UnitTorusDomain) :
      r ^ 2 * ‖⟪(x : UnitTorusL2),p⟫_ℂ‖ ≤ Cdual * N * (r * shiftedFormNorm B' (eζ x)) := by
    have hSourceNorm (x : UnitTorus) : ‖1 - G.χ x‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact (G.χ_defect x).trans (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (G.d_le_one x))
    have hSourceOff (x : UnitTorus) (hx : x ∉ G.region) : G.χ x = 1 := by
      have h := G.χ_defect x
      rw [G.d_off x hx, Real.sqrt_zero] at h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
    rw [hP]
    exact scaled_residual_dual_le m W' G.χ G.ζ G.θ G.χ_smooth G.ζ_smooth G.θ_smooth
      G.ζ_real G.χ_real hWSym' (hWComm' G.χ) G.annular_plateau hr hr₁ hCχ hPos'
      hχBound' G.region_measurable hSourceNorm hSourceOff G.source_plateau u x f hRefθ
      (le_add_of_nonneg_left (norm_nonneg _))
  have hW : A' w = p := by
    rw [show w = w₀ - v from rfl, map_sub, hR'.apply_inverse f]
  have hEnergy : X ^ 2 ≤ C * (r ^ 2 * ‖⟪(w : UnitTorusL2),p⟫_ℂ‖ + ‖D (w : UnitTorusL2)‖ ^ 2) := by
    have h := scaled_physical_localized_residual_energy_le m V' hV' G.ζ G.ζ_smooth G.ζ_real
      (hComm' G.ζ) G.d σ (a / r ^ 2) hr hr₁ hL hK hPos' G.ζ_weight G.ζ_derivative w p hW hSupport
    exact h.trans (by
      rw [mul_add]
      exact add_le_add (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hC₁ (mul_nonneg (sq_nonneg _) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right hCL (sq_nonneg _)))
  let J := unitTorusL2Conjugation.toAddMonoidHom
  have hJ : R'.adjoint f = J (R' f) :=
    adjoint_localDampedInverse_apply_real m hm V' hV' hV'Real G.d hσ hη f hf
  have hPCw : r ^ 2 * ‖⟪(w : UnitTorusL2),p⟫_ℂ‖ ≤ C * N * X :=
    (hPC w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdual' hN) hX)
  have hPCwJ : r ^ 2 * ‖⟪J (w : UnitTorusL2),p⟫_ℂ‖ ≤ C * N * X := by
    have h := hPC (unitTorusDomainConjugation w)
    change r ^ 2 * ‖⟪J (w : UnitTorusL2),p⟫_ℂ‖ ≤
      Cdual * N * (r * shiftedFormNorm B' (eζ (unitTorusDomainConjugation w))) at h
    have hEq : shiftedFormNorm B' (eζ (unitTorusDomainConjugation w)) = shiftedFormNorm B' (eζ w) :=
      shiftedFormNorm_cutoff_conjugation_eq m hm W' G.ζ G.ζ_smooth G.ζ_real hWReal' w
    rw [hEq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdual' hN) hX)
  have hPCvJ : r ^ 2 * ‖⟪J (v : UnitTorusL2),p⟫_ℂ‖ ≤ C * N ^ 2 := by
    have h := hPC (unitTorusDomainConjugation v)
    change r ^ 2 * ‖⟪J (v : UnitTorusL2),p⟫_ℂ‖ ≤
      Cdual * N * (r * shiftedFormNorm B' (eζ (unitTorusDomainConjugation v))) at h
    have hEq : shiftedFormNorm B' (eζ (unitTorusDomainConjugation v)) = shiftedFormNorm B' (eζ v) :=
      shiftedFormNorm_cutoff_conjugation_eq m hm W' G.ζ G.ζ_smooth G.ζ_real hWReal' v
    rw [hEq] at h
    calc
      _ ≤ Cdual * N * (r * shiftedFormNorm B' (eζ v)) := h
      _ ≤ Cdual * N * (Cχ * Cref * N) := mul_le_mul_of_nonneg_left hTest (mul_nonneg hCdual hN)
      _ = (Cdual * Cχ * Cref) * N ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCC' (sq_nonneg N)
  have hCut : r ^ 2 * ‖⟪f,(v : UnitTorusL2) - R f⟫_ℂ‖ ≤ N ^ 2 :=
    scaled_source_cutoff_pair_le G.χ G.d G.region_measurable G.d_off G.χ_defect r f (R f)
  have hRaw := norm_scaled_localDampedDomainInverse_transfer_le m V' D hV' hD hσ.le
    hr ha ha₁ hR' J f (R f) v w hJ rfl hX hN hC hCut ⟨hPCw, hPCwJ, hPCvJ, hEnergy⟩
  have hAmp : N ^ 2 ≤ 2 * localResolventEnergy G.region G.region_measurable r R₀ f :=
    local_damped_amplitude_sq_le m hm V hV G.d G.d_le_one G.region_measurable G.d_off hσ hη r f
  change ‖⟪f,R' f - R f⟫_ℂ‖ ≤ _
  refine hRaw.trans ((mul_le_mul_of_nonneg_left hAmp (by positivity)).trans_eq ?_)
  dsimp only [localTransferConstant, C, Cdual, Cχ, Cref]
  ring

/-- The deterministic phase estimate of v9, Lemma 10.1, for the actual
physical resolvents at positive imaginary absorption. -/
theorem norm_physical_localDamped_phase_sub_le
    (m : ℝ) (hm : 0 < m) (V V' : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    (hV' : ∀ x y, ⟪V' x,y⟫_ℂ = ⟪x,V' y⟫_ℂ)
    (hComm : ∀ (ζ : C(UnitTorus, ℂ)) x, V (torusMultiplication ζ x) = torusMultiplication ζ (V x))
    (hComm' : ∀ (ζ : C(UnitTorus, ℂ)) x, V' (torusMultiplication ζ x) = torusMultiplication ζ (V' x))
    (hV'Real : ∀ x, unitTorusL2Conjugation (V' x) = V' (unitTorusL2Conjugation x))
    {r L K σ y g : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hσ : 0 < σ) (hy : 0 < y) (hg : 0 < g) (ha₁ : y * g ≤ 1) (G : LocalTransferGeometry r K)
    (hAgreeχ : ∀ x, V' (torusMultiplication G.χ x) = V (torusMultiplication G.χ x))
    (hAgreeθ : ∀ x, V' (torusMultiplication G.θ x) = V (torusMultiplication G.θ x))
    (hPos : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤ r ^ 2 *
      (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (V + ((L / r ^ 2 : ℝ) : ℂ) • 1) u⟫_ℂ).re)
    (hPos' : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤ r ^ 2 *
      (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (V' + ((L / r ^ 2 : ℝ) : ℂ) • 1) u⟫_ℂ).re)
    {J : Type*} (s : Finset J) (f : J → UnitTorusL2)
    (hf : ∀ j ∈ s, unitTorusL2Conjugation (f j) = f j) :
    let D := dampingSquareRoot G.d
    let Ry := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ (y * g / r ^ 2) D)
    let Ry' := boundedPerturbedDomainInverse m hm (V' - Complex.I • localDamping σ (y * g / r ^ 2) D)
    let R₀ := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ 0 D)
    ‖Complex.exp ((g⁻¹ : ℂ) * (∑ j ∈ s, ⟪f j,Ry' (f j)⟫_ℂ) * Complex.I) -
        Complex.exp ((g⁻¹ : ℂ) * (∑ j ∈ s, ⟪f j,Ry (f j)⟫_ℂ) * Complex.I)‖ ≤
      localTransferConstant L K * (r ^ 2)⁻¹ / (g ^ 2 * y) *
        ∑ j ∈ s, localResolventEnergy G.region G.region_measurable r R₀ (f j) := by
  dsimp only
  let D := dampingSquareRoot G.d
  let Q := localDamping σ (y * g / r ^ 2) D
  let R := boundedPerturbedDomainInverse m hm (V - Complex.I • Q)
  let R' := boundedPerturbedDomainInverse m hm (V' - Complex.I • Q)
  let R₀ := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ 0 D)
  have hD := dampingSquareRoot_inner_symmetric G.d
  have ha := mul_pos hy hg
  have hη : 0 ≤ y * g / r ^ 2 := div_nonneg ha.le (sq_nonneg r)
  have hIm (j : J) : 0 ≤ (⟪f j,R (f j)⟫_ℂ).im := by
    have h := localDampedDomainInverse_inner_im m hm V D hV hD hσ hη (f j)
    change (⟪f j,R (f j)⟫_ℂ).im = _ at h
    rw [h]
    exact add_nonneg (mul_nonneg hσ.le (sq_nonneg _)) (mul_nonneg hη (sq_nonneg _))
  have hIm' (j : J) : 0 ≤ (⟪f j,R' (f j)⟫_ℂ).im := by
    have h := localDampedDomainInverse_inner_im m hm V' D hV' hD hσ hη (f j)
    change (⟪f j,R' (f j)⟫_ℂ).im = _ at h
    rw [h]
    exact add_nonneg (mul_nonneg hσ.le (sq_nonneg _)) (mul_nonneg hη (sq_nonneg _))
  refine norm_localResolventPhase_scaled_transfer_le s (fun j => ⟪f j,R (f j)⟫_ℂ)
    (fun j => ⟪f j,R' (f j)⟫_ℂ) (fun j => localResolventEnergy G.region G.region_measurable r R₀ (f j))
    hr hy hg (fun j _ => hIm j) (fun j _ => hIm' j) ?_
  intro j hj
  rw [← inner_sub_right]
  exact norm_physical_localDamped_pair_sub_le m hm V V' hV hV' hComm hComm' hV'Real
    hr hr₁ hL hK hσ ha ha₁ G hAgreeχ hAgreeθ hPos hPos' (f j) (hf j hj)

end FixedMass
