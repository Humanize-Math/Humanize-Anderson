import FixedMass.RareMarkedChartDomain
import FixedMass.RareCenteredTestedEquation
import FixedMass.RareMarkedFreeRemainder

/-! Identification of the tested bare term with the Euclidean Laplacian
on the actual centered chart. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance rareCenteredTestedLaplacianUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem rareNegativeLaplacianComplex_ofReal_test (k : RareWeakPDETest) :
    rareNegativeLaplacianComplex (fun x => (k.value x : ℂ)) =
      fun x => (k.negativeLaplacian x : ℂ) := by
  have hK : ContDiff ℝ ∞ (fun x => (k.value x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp k.smooth
  funext x
  simp only [rareNegativeLaplacianComplex,rareDirectionalJet_eq_iterated _ hK,
    RareWeakPDETest.negativeLaplacian,Complex.ofReal_neg,Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change iteratedFDeriv ℝ 2 (Complex.ofRealCLM ∘ k.value) x (fun _ => Pi.single i 1) = _
  have h2 : ContDiff ℝ 2 k.value := k.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left h2.contDiffAt le_rfl] <;> rfl

private theorem rareCenteredComplexRestriction_eq_periodization (L : ℝ) [Fact (0 < L)]
    (f : EuclideanRealL2) {g : Coordinates 4 → ℂ}
    (hFg : (fun x => (f x : ℂ)) =ᵐ[(volume : Measure (Coordinates 4))] g)
    (hg : ContDiff ℝ ∞ g) (hGc : HasCompactSupport g)
    (hSupp : tsupport g ⊆ rareCenteredOpenCell L) :
    rareCenteredComplexRestriction L f = torusInitialDataL2 (rareCenteredSmoothPeriodization L hg hGc hSupp) := by
  let F := rareCenteredSmoothPeriodization L hg hGc hSupp
  let r := rareCenteredTorusRestriction L f
  let μ : Measure (PAMTorus L) := volume
  let ρ := rareCenteredRepresentative L
  have hPull : ∀ᵐ x ∂μ, (f (ρ x) : ℂ) = g (ρ x) :=
    (rareCenteredRepresentative_measurePreserving L).quasiMeasurePreserving.ae (ae_restrict_of_ae hFg)
  have hC : ⇑(rareTorusComplexify L r) =ᵐ[μ] fun x => (r x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL r
  have hR : ⇑r =ᵐ[μ] f ∘ ρ := rareCenteredTorusRestriction_coe L f
  have hF : ⇑(torusInitialDataL2 F) =ᵐ[μ] F :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ F
  apply Lp.ext
  filter_upwards [hC,hR,hF,hPull] with x hxC hxR hxF hxPull
  change rareTorusComplexify L r x = torusInitialDataL2 F x
  rw [hxC,hxR,hxF]
  exact hxPull

private theorem rareCenteredComplexRestriction_add_real_smul (L : ℝ) [Fact (0 < L)]
    (f g : EuclideanRealL2) (c : ℝ) :
    rareCenteredComplexRestriction L (f+c • g) =
      rareCenteredComplexRestriction L f + (c:ℂ) • rareCenteredComplexRestriction L g := by
  simp only [rareCenteredComplexRestriction,rareCenteredTorusRestriction_eq_adjoint L,map_add,map_smul]
  rfl

set_option maxHeartbeats 2600000 in
/-- The chart test and its massive free image are the restrictions of the
Euclidean smooth test and its negative Laplacian plus mass. -/
theorem exists_rareCenteredWeakPDETest_free_domain (L m : ℝ) [Fact (0 < L)]
    (k : RareWeakPDETest) (hSupp : tsupport k.value ⊆ rareCenteredOpenCell L) :
    ∃ q : torusFreeDomain L,
      (q : PhysicalTorusL2 L) = rareCenteredComplexRestriction L k.asLp ∧
      rareTorusMassive L m q =
        rareCenteredComplexRestriction L (k.negativeLaplacianAsLp + m • k.asLp) := by
  let f (x : Coordinates 4) := (k.value x : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp k.smooth
  have hSub : tsupport f ⊆ tsupport k.value :=
    closure_mono fun x hx hK => hx (by simp only [f,hK,Complex.ofReal_zero])
  have hFc : HasCompactSupport f := k.compact.of_isClosed_subset isClosed_closure hSub
  have hFs : tsupport f ⊆ rareCenteredOpenCell L := hSub.trans hSupp
  let g := rareNegativeLaplacianComplex f
  have hg : ContDiff ℝ ∞ g := contDiff_rareNegativeLaplacianComplex hf
  have hGs : tsupport g ⊆ tsupport f := tsupport_rareNegativeLaplacianComplex_subset hf
  have hGc : HasCompactSupport g := hFc.of_isClosed_subset isClosed_closure hGs
  have hfk : (fun x => (k.asLp x : ℂ)) =ᵐ[(volume : Measure (Coordinates 4))] f :=
    (MemLp.coeFn_toLp _ : ⇑k.asLp =ᵐ[volume] k.value).mono fun _ hx => congrArg Complex.ofReal hx
  have hgk : (fun x => (k.negativeLaplacianAsLp x : ℂ)) =ᵐ[(volume : Measure (Coordinates 4))] g := by
    rw [show g = fun x => (k.negativeLaplacian x : ℂ) from rareNegativeLaplacianComplex_ofReal_test k]
    exact (MemLp.coeFn_toLp _ : ⇑k.negativeLaplacianAsLp =ᵐ[volume] k.negativeLaplacian).mono
      fun _ hx => congrArg Complex.ofReal hx
  obtain ⟨q,hq,hGen⟩ := rareCenteredSmoothPeriodization_free_domain L m hf hFc hFs
  have hF := rareCenteredComplexRestriction_eq_periodization L k.asLp hfk hf hFc hFs
  have hG := rareCenteredComplexRestriction_eq_periodization L k.negativeLaplacianAsLp hgk hg hGc (hGs.trans hFs)
  refine ⟨q,hq.trans hF.symm,?_⟩
  rw [rareCenteredComplexRestriction_add_real_smul,hF,hG]
  exact hGen

private theorem rareUnitTorus_conjugation_eq_of_rescaling_restriction (L : ℝ) [Fact (0 < L)]
    (u : UnitTorusL2) (f : EuclideanRealL2)
    (hEq : rareTorusRescaling L u = rareCenteredComplexRestriction L f) :
    unitTorusL2Conjugation u = u := by
  apply (rareTorusRescaling L).injective
  apply Lp.ext
  have hC : ⇑(rareTorusRescaling L u) =ᵐ[(volume : Measure (PAMTorus L))]
      fun x => (rareCenteredTorusRestriction L f x : ℂ) := by
    rw [hEq]
    exact Complex.ofRealCLM.coeFn_compLpL _
  filter_upwards [rareTorusRescaling_conjugation_coe L u,hC] with x hx hCx
  exact hx.trans (by rw [hCx,Complex.conj_ofReal])

/-- The original-scale Fourier-domain test is real and its bare image
scales by the inverse square of the large chart period. -/
theorem exists_rareCenteredWeakPDETest_unit_domain (L m : ℝ) [Fact (0 < L)] (hm : 0 < m)
    (k : RareWeakPDETest) (hSupp : tsupport k.value ⊆ rareCenteredOpenCell L) :
    ∃ q : UnitTorusDomain,
      unitTorusL2Conjugation (q : UnitTorusL2) = (q : UnitTorusL2) ∧
      rareTorusRescaling L (q : UnitTorusL2) = rareCenteredComplexRestriction L k.asLp ∧
      (L^2)⁻¹ • rareTorusRescaling L (bareDomainOperator m q) =
        rareCenteredComplexRestriction L (k.negativeLaplacianAsLp + (m/L^2) • k.asLp) := by
  obtain ⟨v,hv,hGen⟩ := exists_rareCenteredWeakPDETest_free_domain L (m/L^2) k hSupp
  obtain ⟨q,hq,hRes⟩ := exists_rareUnitDomainOfRescaled L m hm v
  have hq' := hq.trans hv
  refine ⟨q,rareUnitTorus_conjugation_eq_of_rescaling_restriction L q k.asLp hq',hq',?_⟩
  rw [hRes]
  change (((L^2)⁻¹ : ℝ):ℂ) • (((L^2 : ℝ):ℂ) • rareTorusMassive L (m/L^2) v) = _
  rw [Complex.ofReal_inv,smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (Fact.out : 0 < L)).ne'),one_smul]
  exact hGen

theorem rareCenteredUnitRealification_eq_embedding_of_rescaling_restriction (L : ℝ) [Fact (0 < L)]
    (u : UnitTorusL2) (f : EuclideanRealL2)
    (hRes : rareTorusRescaling L u = rareCenteredComplexRestriction L f) :
    rareCenteredUnitRealification L u = centeredTorusL2Embedding L (rareCenteredTorusRestriction L f) := by
  let r := rareCenteredTorusRestriction L f
  let μ : Measure (PAMTorus L) := volume
  let R := Complex.reCLM.compLpL 2 μ
  let C := rareTorusComplexify L
  have hCR : R (C r) = r := by
    apply Lp.ext
    have hC : ⇑(C r) =ᵐ[μ] fun x => (r x:ℂ) := Complex.ofRealCLM.coeFn_compLpL r
    have hR : ⇑(R (C r)) =ᵐ[μ] fun x => (C r x).re := Complex.reCLM.coeFn_compLpL (C r)
    filter_upwards [hR,hC] with x hx hCx
    rw [hx,hCx,Complex.ofReal_re]
  change centeredTorusL2Embedding L (R (rareTorusRescaling L u)) = centeredTorusL2Embedding L r
  calc
    _ = centeredTorusL2Embedding L (R (C r)) :=
      congrArg (fun z => centeredTorusL2Embedding L (R z)) hRes
    _ = _ := congrArg (centeredTorusL2Embedding L) hCR

theorem rareCenteredUnitRealification_eq_of_rescaling_restriction (L : ℝ) [Fact (0 < L)]
    (u : UnitTorusL2) (f : EuclideanRealL2)
    (hRes : rareTorusRescaling L u = rareCenteredComplexRestriction L f)
    (hSupp : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → f x = 0) :
    rareCenteredUnitRealification L u = f :=
  (rareCenteredUnitRealification_eq_embedding_of_rescaling_restriction L u f hRes).trans
    (centeredTorusL2Embedding_restriction_eq_of_support L f hSupp)

private theorem rareWeakPDETest_negativeLaplacian_tsupport_subset (k : RareWeakPDETest) :
    tsupport k.negativeLaplacian ⊆ tsupport k.value := by
  have hSupp (g : Coordinates 4 → ℝ) : tsupport (fun x => (g x : ℂ)) = tsupport g := by
    apply congrArg closure
    ext x
    exact Complex.ofReal_ne_zero
  have hK : ContDiff ℝ ∞ (fun x => (k.value x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp k.smooth
  simpa only [rareNegativeLaplacianComplex_ofReal_test,hSupp] using tsupport_rareNegativeLaplacianComplex_subset hK

private theorem rareChartAsLp_zero_off_cell (L : ℝ) (f : EuclideanRealL2) {F : Coordinates 4 → ℝ}
    (hRep : ⇑f =ᵐ[(volume : Measure (Coordinates 4))] F) (hSupp : tsupport F ⊆ rareCenteredOpenCell L) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → f x = 0 := by
  filter_upwards [hRep] with x hx hOut
  rw [hx]
  by_contra hn
  exact hOut (rareCenteredOpenCell_subset L (hSupp (subset_tsupport _ hn)))

private theorem terminalSmoothing_bareGreen_commute {m α τ : ℝ} (hm : 0 < m)
    (hα : 0 ≤ α) (hτ : 0 < τ) (u : UnitTorusL2) :
    terminalSmoothing α τ hα hτ (bareGreen m hm u) =
      bareGreen m hm (terminalSmoothing α τ hα hτ u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext i
  simp only [terminalSmoothing_repr,bareGreen,torusFreeResolvent_repr]
  ring

private theorem rareCenteredUnitRealification_terminalSmoothing (L : ℝ) [Fact (0 < L)]
    {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ) (u : UnitTorusL2)
    (hu : unitTorusL2Conjugation u = u) :
    rareCenteredUnitRealification L (terminalSmoothing α τ hα hτ u) =
      rareCenteredSmoothing L (α*(L^2*τ)) (mul_nonneg hα (mul_nonneg (sq_nonneg L) hτ.le))
        (rareCenteredUnitRealification L u) := by
  rw [← rareCenteredRealize_transport_terminalSmoothing L hα hτ,
    rareCenteredUnitRealification_apply_realize L _ u hu,rareTransportOperator_apply]
  rfl

set_option maxHeartbeats 3200000 in
/-- The tested bare pairing on the original domain equals the Euclidean
Laplacian and mass terms on the same real centered solution. -/
theorem rareCenteredWeakPDETest_bare_pairing_of_unit_domain (L m : ℝ) [Fact (0 < L)] (hm : 0 < m)
    {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) (k : RareWeakPDETest) (hSupp : tsupport k.value ⊆ rareCenteredOpenCell L)
    (q u : UnitTorusDomain) (hq : unitTorusL2Conjugation (q : UnitTorusL2) = (q : UnitTorusL2))
    (hMass : (L^2)⁻¹ • rareTorusRescaling L (bareDomainOperator m q) =
      rareCenteredComplexRestriction L (k.negativeLaplacianAsLp + (m/L^2) • k.asLp)) :
    let E := rareCenteredUnitRealification L
    let S := terminalSmoothing α τ hα.le hτ
    let Sₗ := rareCenteredSmoothing L (α*(L^2*τ)) (mul_nonneg hα.le (mul_nonneg (sq_nonneg L) hτ.le))
    ⟪E (S q),(L^2)⁻¹ • E (bareDomainOperator m u)⟫_ℝ =
      ⟪Sₗ k.negativeLaplacianAsLp,E u⟫_ℝ + (m/L^2)*⟪Sₗ k.asLp,E u⟫_ℝ := by
  intro E S Sₗ
  let c := (L^2)⁻¹
  let F := k.negativeLaplacianAsLp + (m/L^2) • k.asLp
  let v : UnitTorusL2 := c • bareDomainOperator m q
  have hV : rareTorusRescaling L v = rareCenteredComplexRestriction L F := by
    change rareTorusRescaling L ((c:ℂ) • bareDomainOperator m q) = _
    rw [map_smul]
    exact hMass
  have hv := rareUnitTorus_conjugation_eq_of_rescaling_restriction L v F hV
  have hK0 := rareChartAsLp_zero_off_cell L k.asLp (MemLp.coeFn_toLp _) hSupp
  have hLap0 := rareChartAsLp_zero_off_cell L k.negativeLaplacianAsLp (MemLp.coeFn_toLp _)
    ((rareWeakPDETest_negativeLaplacian_tsupport_subset k).trans hSupp)
  have hF : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → F x = 0 := by
    filter_upwards [Lp.coeFn_add k.negativeLaplacianAsLp ((m/L^2) • k.asLp),
      Lp.coeFn_smul (m/L^2) k.asLp,hK0,hLap0] with x hx hxs hk hl
    intro hOut
    change (k.negativeLaplacianAsLp + (m/L^2) • k.asLp) x = 0
    rw [hx,Pi.add_apply,hxs,Pi.smul_apply,hk hOut,hl hOut,smul_zero,add_zero]
  have hE := rareCenteredUnitRealification_eq_of_rescaling_restriction L v F hV hF
  have hDq : bareGreen m hm (bareDomainOperator m q) = (q : UnitTorusL2) :=
    (bareGreen_isDomainInverse m hm).inverse_apply q
  have hDu : bareGreen m hm (bareDomainOperator m u) = (u : UnitTorusL2) :=
    (bareGreen_isDomainInverse m hm).inverse_apply u
  have hMove : ⟪S q,bareDomainOperator m u⟫_ℂ = ⟪S (bareDomainOperator m q),(u : UnitTorusL2)⟫_ℂ := by
    calc
      _ = ⟪S (bareGreen m hm (bareDomainOperator m q)),bareDomainOperator m u⟫_ℂ :=
        congrArg (fun x : UnitTorusL2 => ⟪S x,bareDomainOperator m u⟫_ℂ) hDq.symm
      _ = ⟪bareGreen m hm (S (bareDomainOperator m q)),bareDomainOperator m u⟫_ℂ := by
        rw [show S (bareGreen m hm (bareDomainOperator m q)) = _ from
          terminalSmoothing_bareGreen_commute hm hα.le hτ (bareDomainOperator m q)]
      _ = _ := by rw [bareGreen_inner_symmetric,hDu]
  have hSq : unitTorusL2Conjugation (S q) = S q := by
    change unitTorusL2Conjugation (terminalSmoothing α τ hα.le hτ q) = _
    rw [terminalSmoothing_conjugation_commutes hα hτ,hq]
  have hSv : unitTorusL2Conjugation (S v) = S v := by
    change unitTorusL2Conjugation (terminalSmoothing α τ hα.le hτ v) = _
    rw [terminalSmoothing_conjugation_commutes hα hτ,hv]
  calc
    _ = c * (⟪S q,bareDomainOperator m u⟫_ℂ).re := by
      rw [real_inner_smul_right,rareCenteredUnitRealification_inner_left L (S q) _ hSq]
    _ = (⟪S v,(u : UnitTorusL2)⟫_ℂ).re := by
      rw [hMove,show S v = (c:ℂ) • S (bareDomainOperator m q) from S.map_smul c _,
        inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    _ = ⟪E (S v),E u⟫_ℝ := (rareCenteredUnitRealification_inner_left L (S v) u hSv).symm
    _ = ⟪Sₗ F,E u⟫_ℝ := by
      have hS : E (S v) = Sₗ (E v) := rareCenteredUnitRealification_terminalSmoothing L hα.le hτ v hv
      rw [hS,hE]
    _ = _ := by
      dsimp only [F]
      rw [map_add,map_smul,inner_add_left,real_inner_smul_left]

set_option maxHeartbeats 2600000 in
/-- On the expanding charts a single sequence of real unit-domain tests
represents the fixed Euclidean probe and gives the bare pairing for all
smoothing indices. -/
theorem RareRayleighScales.exists_eventually_rareCenteredWeakPDETest_bare_pairing
    (d : RareRayleighScales) {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (u : ℕ → UnitTorusDomain) (k : RareWeakPDETest) :
    let E (n : ℕ) := @rareCenteredUnitRealification (d.L n) (d.hL₀ n)
    let S (j n : ℕ) := terminalSmoothing α (d.τ j n) hα.le (d.hτ₀ j n)
    let Sₗ (j n : ℕ) := @rareCenteredSmoothing (d.L n) (d.hL₀ n) (α*d.s j n)
      (mul_pos hα (d.s_pos j n)).le
    ∃ q : ℕ → UnitTorusDomain, ∀ᶠ n in atTop,
      unitTorusL2Conjugation (q n : UnitTorusL2) = (q n : UnitTorusL2) ∧ E n (q n) = k.asLp ∧
      (∀ j, E n (S j n (q n)) = Sₗ j n k.asLp) ∧
      (∀ j, ⟪E n (S j n (q n)),((d.L n)^2)⁻¹ • E n (bareDomainOperator m (u n))⟫_ℝ =
        ⟪Sₗ j n k.negativeLaplacianAsLp,E n (u n)⟫_ℝ +
        d.mass m n*⟪Sₗ j n k.asLp,E n (u n)⟫_ℝ) := by
  classical
  intro E S Sₗ
  let Good (n : ℕ) (q : UnitTorusDomain) : Prop :=
    unitTorusL2Conjugation (q : UnitTorusL2) = (q : UnitTorusL2) ∧ E n q = k.asLp ∧
      (∀ j, E n (S j n q) = Sₗ j n k.asLp) ∧
      (∀ j, ⟪E n (S j n q),((d.L n)^2)⁻¹ • E n (bareDomainOperator m (u n))⟫_ℝ =
        ⟪Sₗ j n k.negativeLaplacianAsLp,E n (u n)⟫_ℝ +
        d.mass m n*⟪Sₗ j n k.asLp,E n (u n)⟫_ℝ)
  have hGood : ∀ᶠ n in atTop, ∃ q, Good n q := by
    filter_upwards [eventually_support_subset_rareCenteredOpenCell d.hL k] with n hn
    letI : Fact (0 < d.L n) := d.hL₀ n
    obtain ⟨q,hq,hRes,hMass⟩ := exists_rareCenteredWeakPDETest_unit_domain (d.L n) m hm k hn
    have hE : E n q = k.asLp := rareCenteredUnitRealification_eq_of_rescaling_restriction (d.L n) q k.asLp
      hRes (rareChartAsLp_zero_off_cell (d.L n) k.asLp (MemLp.coeFn_toLp _) hn)
    refine ⟨q,hq,hE,?_,?_⟩
    · intro j
      have h := rareCenteredUnitRealification_terminalSmoothing (d.L n) hα.le (d.hτ₀ j n) q hq
      change E n (S j n q) = Sₗ j n (E n q) at h
      rw [h,hE]
    · intro j
      exact rareCenteredWeakPDETest_bare_pairing_of_unit_domain (d.L n) m hm hα (d.hτ₀ j n) k hn q (u n) hq hMass
  let q (n : ℕ) := if h : ∃ q, Good n q then h.choose else 0
  refine ⟨q,hGood.mono fun n hn => ?_⟩
  dsimp only [q]
  rw [dif_pos hn]
  exact hn.choose_spec

end
end FixedMass
