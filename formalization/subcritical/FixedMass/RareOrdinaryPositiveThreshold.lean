import FixedMass.RareOrdinaryEffectiveKernelLimit
import FixedMass.RareOrdinaryCutoffProbeLimit
import FixedMass.RareOrdinaryLinearKernelBound
import FixedMass.RareOrdinaryPointLimit
import FixedMass.RareOrdinaryWeakSource
import FixedMass.RareRayleighCenteredSquare

/-! The selected positive-threshold sequence contradicts the weak
ordinary equation and the sharp Sobolev profile-cost bound. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem rare_ordinary_centered_inverse_symmetric
    (L : ℝ) [Fact (0 < L)] {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator)
    (hInv : IsUnit (1 - U*cutoffGreen m τ hm hτ))
    (hSym : ∀ f g, ⟪U f,g⟫_ℂ = ⟪f,U g⟫_ℂ)
    (f g : EuclideanRealL2) :
    ⟪f,rareCenteredRealize (rareScaledScreenedInverse L m τ hm hτ U) g⟫_ℝ =
      ⟪g,rareCenteredRealize (rareScaledScreenedInverse L m τ hm hτ U) f⟫_ℝ := by
  let J := rareTorusRescaling L
  let p := J.symm (rareCenteredComplexRestriction L f)
  let q := J.symm (rareCenteredComplexRestriction L g)
  have hp : J p = rareCenteredComplexRestriction L f := J.apply_symm_apply _
  have hq : J q = rareCenteredComplexRestriction L g := J.apply_symm_apply _
  rw [rareCenteredRealize_inner_eq_restriction,rareCenteredRealize_inner_eq_restriction,
    ← hp,← hq,rareScaledScreenedInverse_apply,rareScaledScreenedInverse_apply,
    inner_smul_right,inner_smul_right,J.inner_map_map,J.inner_map_map]
  have hR := domainInverse_inner_symmetric (screenedInverse_isDomainInverse hm hτ hInv)
    (screenedOperator_inner_symmetric hm hτ U hSym)
  rw [← hR p q]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← Complex.conj_re ⟪screenedInverse m τ hm hτ U p,q⟫_ℂ,inner_conj_symm]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem exists_rareOrdinary_positiveThreshold_contradiction_of_form_domain
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (L : ℕ → ℝ)
      (hL₀ : ∀ n, Fact (0 < L n)) (hL : Tendsto L atTop atTop)
      (U : ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω),
      let r (n : ℕ) := (L n)⁻¹
      let hr (n : ℕ) := inv_pos.mpr (hL₀ n).out
      let τ (n : ℕ) := (r n)^2
      let hτ (n : ℕ) := pow_pos (hr n) 2
      let V (n : ℕ) := effectivePotential (cutoffGreen m (τ n) hm (hτ n)) ((U n).operator (ω n))
      let Q := rareEuclideanCorrection zero_lt_one
      let A (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
        (@rareScaledScreenedInverse (L n) m (τ n) (hL₀ n) hm (hτ n) ((U n).operator (ω n)))
      (∀ n, physicalScreeningGapAt m hm (hr n) δ ((U n).operator (ω n))) →
      ∀ (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2),
      (∀ f g, Tendsto (fun n ↦ ⟪f,A n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ)) →
      ∀ (hTalenti : TalentiSharpSobolev4) (h : EuclideanRealL2) {κ z c v : ℝ},
      0 < κ → κ ≤ 1 → 0 < z → 0 ≤ c → 0 ≤ v →
      Real.sqrt (∫ x,(h x)^2) ≤ (1-κ)*Real.sqrt sobolevSq → ‖h‖ ≤ M →
      ‖h‖ ≤ Real.sqrt (2*(c*z^2)*v) → B*Real.sqrt (2*c*v) < 1 →
      (∀ f : EuclideanRealL2, MemLp (⇑(R f)) 4 volume) →
      (∀ f k : RareWeakPDETest,
        ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ+⟪k.asLp,Q (R f.asLp)⟫_ℝ -
          (∫ x,h x*k.value x*R f.asLp x) = ⟪k.asLp,f.asLp⟫_ℝ) →
      ∀ (u v' : ℕ → Coordinates 4) (x y : Coordinates 4) (zₙ eₙ : ℕ → ℝ),
      Tendsto u atTop (𝓝 x) → Tendsto v' atTop (𝓝 y) →
      Tendsto zₙ atTop (𝓝 z) → Tendsto eₙ atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1-eₙ n)*zₙ n ≤
        physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (V n)
          (rareRoughCellProjection (r n) 0 (u n)) (rareRoughCellProjection (r n) 0 (v' n))) → False := by
  obtain ⟨D,γ,a,hD,hγ,_,hWeighted⟩ := exists_rareCenteredScreenedInverse_localizedPair_bound hm hδ
  obtain ⟨B,hB,hLin⟩ := exists_weighted_rareOrdinaryLinearKernel_le (a := a) hα hD hγ hM
  refine ⟨B,hB,?_⟩
  intro Ω _ L hL₀ hL U ω r hr τ hτ V Q A hGap R hR hTalenti h κ z c v hκ hκ₁ hz hc hv hSmall hh hCost hBudget
    hL4 hEq u v' x y zₙ eₙ hu hv' hzₙ heₙ hHit
  let W (n : ℕ) := (U n).operator (ω n)
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hLr (n : ℕ) : L n*r n = 1 := mul_inv_cancel₀ (hL₀ n).out.ne'
  have hScale (n : ℕ) : (L n)^2*τ n = 1 := by rw [show τ n = (r n)^2 from rfl,← mul_pow,hLr,one_pow]
  have hSc : Tendsto (fun n ↦ (L n)^2*τ n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr (fun n ↦ (hScale n).symm)
  have hLen : Tendsto (fun n ↦ L n*r n) atTop (𝓝 1) := tendsto_const_nhds.congr (fun n ↦ (hLr n).symm)
  have hUSym (n : ℕ) := (U n).operator_inner_symmetric (ω n)
  have hInv (n : ℕ) : IsUnit (1-W n*cutoffGreen m (τ n) hm (hτ n)) :=
    screenedFactor_isUnit_of_positive_gap hm (hτ n) (div_pos hδ (hτ n)) _ (hUSym n) (hGap n)
  have hA : ∀ᶠ n in atTop, ‖A n‖ ≤ 1/δ := .of_forall fun n ↦ by
    letI : Fact (0 < L n) := hL₀ n
    exact (rareCenteredRealize_norm_le _).trans ((rareScaledScreenedInverse_norm_le hm (hτ n) hδ (W n)
      (hUSym n) (hGap n)).trans_eq (by rw [hScale]))
  have hRSym (f g : EuclideanRealL2) : ⟪f,R g⟫_ℝ = ⟪R f,g⟫_ℝ := by
    calc
      _ = ⟪g,R f⟫_ℝ := by
        refine tendsto_nhds_unique (hR f g) ((hR g f).congr ?_)
        intro n
        letI : Fact (0 < L n) := hL₀ n
        exact (rare_ordinary_centered_inverse_symmetric (L n) hm (hτ n) (W n) (hInv n) (hUSym n) f g).symm
      _ = _ := real_inner_comm _ _
  have hQ (w : EuclideanRealL2) : 0 ≤ ⟪w,Q w⟫_ℝ := rareEuclideanCorrection_form_nonneg zero_lt_one w
  have hEq' := rareOrdinary_weak_tests_of_all_sources R Q h hEq
  let s (_ : ℕ) := α
  have hs₀ (n : ℕ) : 0 < s n := hα
  have hs : Tendsto s atTop (𝓝 α) := tendsto_const_nhds
  choose P hP using fun x ↦ exists_tendsto_rareCenteredUnitCutoffProbe L τ s hL₀ hτ hs₀ hm zero_lt_one hα hL hSc hs x
  choose K hKCoe hK using fun x ↦ exists_tendsto_rareCenteredUnitHeatVector L s hL₀ hs₀ hα hL hs x
  have hResp (x : Coordinates 4) (f : EuclideanRealL2)
      (hF : ⇑f =ᵐ[volume] fun w ↦ euclideanHeat4 α (x-w)*h w) : R (P x) = K x+R f := by
    have hF' : ⇑f =ᵐ[volume] fun w ↦ h w*K x w := by
      filter_upwards [hF,hKCoe x] with w h₁ h₂
      rw [h₁,h₂,mul_comm]
    exact rareOrdinary_resolvent_identity_of_weak_probes hTalenti R Q h hκ hκ₁ hSmall hQ hEq' hL4
      (P x) (K x) f (memLp_four_of_euclideanHeat4_coe hα x (K x) (hKCoe x))
      (rareCenteredUnitCutoffProbe_limit_weak_tests L τ s hL₀ hτ hs₀ hm zero_lt_one hα hL hSc hs
        x (P x) (K x) (hP x) (hK x) (hKCoe x)) hF'
  have hLinear := hLin R hRSym (hWeighted L r hL₀ hr hL hr₀ hLen U ω (.of_forall hGap) R hR)
    h hh K P hKCoe hResp x y
  let k := ⟪P x,R (P y)⟫_ℝ-⟪P x,K y⟫_ℝ
  have hKernel := tendsto_rareOrdinaryEffectiveKernel_of_probes L τ s hL₀ hτ hs₀ hm W hInv
    (fun n ↦ (U n).operator_conjugation_commutes (ω n)) R hA hR P K hP hK x y
  have hFixed : Tendsto (fun n ↦ (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos (hr n))) (V n)
      (rareRoughCellProjection (r n) 0 x,rareRoughCellProjection (r n) 0 y)) atTop (𝓝 (k:ℂ)) := by
    refine hKernel.congr' (.of_forall fun n ↦ ?_)
    let X := torusProjection4 1 (r n • x)
    let Y := torusProjection4 1 (r n • y)
    change (r n)^6 • physicalHeatSmoothedKernel (mul_pos (sq_pos_of_pos (hr n)) hα) (V n) (X,Y) =
      (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos (hr n))) (V n) (0+X,0+Y)
    rw [zero_add,zero_add]
    exact congrArg (fun w : ℂ ↦ (r n)^6 • w)
      (physicalHeatSmoothedKernel_congr_time _ _ (mul_comm _ _) (V n) X Y)
  have hLim := tendsto_physicalRoughKernelEnvelope_moving_of_scaledKernel hm hδ hα r hr hr₀ U ω (.of_forall hGap)
    (fun _ ↦ 0) u v' x y hu hv' (k:ℂ) hFixed
  have hObs := rareOrdinary_threshold_le_kernel_limit zₙ eₙ _ hzₙ heₙ hLim hHit
  rw [Complex.norm_real,Real.norm_eq_abs] at hObs
  exact rareOrdinary_positiveThreshold_contradiction hz hc hv hB.le hCost (hObs.trans hLinear) hBudget

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem exists_rareOrdinary_positiveThreshold_contradiction_of_weak_equations
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (L : ℕ → ℝ)
      (hL₀ : ∀ n, Fact (0 < L n)) (hL : Tendsto L atTop atTop)
      (U : ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω),
      let r (n : ℕ) := (L n)⁻¹
      let hr (n : ℕ) := inv_pos.mpr (hL₀ n).out
      let τ (n : ℕ) := (r n)^2
      let hτ (n : ℕ) := pow_pos (hr n) 2
      let V (n : ℕ) := effectivePotential (cutoffGreen m (τ n) hm (hτ n)) ((U n).operator (ω n))
      let Q := rareEuclideanCorrection zero_lt_one
      let A (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
        (@rareScaledScreenedInverse (L n) m (τ n) (hL₀ n) hm (hτ n) ((U n).operator (ω n)))
      (∀ n, physicalScreeningGapAt m hm (hr n) δ ((U n).operator (ω n))) →
      ∀ (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2),
      (∀ f g, Tendsto (fun n ↦ ⟪f,A n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ)) →
      ∀ (hTalenti : TalentiSharpSobolev4) (h : EuclideanRealL2) {κ z c v : ℝ},
      0 < κ → κ ≤ 1 → 0 < z → 0 ≤ c → 0 ≤ v →
      Real.sqrt (∫ x,(h x)^2) ≤ (1-κ)*Real.sqrt sobolevSq → ‖h‖ ≤ M →
      ‖h‖ ≤ Real.sqrt (2*(c*z^2)*v) → B*Real.sqrt (2*c*v) < 1 →
      (∀ f : RareWeakPDETest, ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧
        ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t (R f.asLp)-R f.asLp‖ ≤ C*t^β) →
      (∀ f k : RareWeakPDETest,
        ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ+⟪k.asLp,Q (R f.asLp)⟫_ℝ -
          (∫ x,h x*k.value x*R f.asLp x) = ⟪k.asLp,f.asLp⟫_ℝ) →
      ∀ (u v' : ℕ → Coordinates 4) (x y : Coordinates 4) (zₙ eₙ : ℕ → ℝ),
      Tendsto u atTop (𝓝 x) → Tendsto v' atTop (𝓝 y) →
      Tendsto zₙ atTop (𝓝 z) → Tendsto eₙ atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1-eₙ n)*zₙ n ≤
        physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (V n)
          (rareRoughCellProjection (r n) 0 (u n)) (rareRoughCellProjection (r n) 0 (v' n))) → False := by
  obtain ⟨B,hB,hMain⟩ := exists_rareOrdinary_positiveThreshold_contradiction_of_form_domain hm hδ hα hM
  refine ⟨B,hB,?_⟩
  intro Ω _ L hL₀ hL U ω r hr τ hτ V Q A hGap R hR hTalenti h κ z c v hκ hκ₁ hz hc hv hSmall hh hCost hBudget
    hRate hEq u v' x y zₙ eₙ hu hv' hzₙ heₙ hHit
  have hQ (w : EuclideanRealL2) : 0 ≤ ⟪w,Q w⟫_ℝ := rareEuclideanCorrection_form_nonneg zero_lt_one w
  have hL₄ := rareOrdinary_form_domain_of_all_sources hTalenti R Q h hκ hκ₁ hSmall hQ hRate hEq
  exact hMain L hL₀ hL U ω hGap R hR hTalenti h hκ hκ₁ hz hc hv hSmall hh hCost hBudget
    hL₄ hEq u v' x y zₙ eₙ hu hv' hzₙ heₙ hHit

end FixedMass
