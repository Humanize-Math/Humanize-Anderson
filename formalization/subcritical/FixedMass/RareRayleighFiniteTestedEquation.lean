import FixedMass.RareCenteredFiniteTestedEquation
import FixedMass.RareBesselTest

/-! The finite tested identity along the actual centered rare resolvent
sequence. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance rareRayleighFiniteTestedEquationUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem rareUnitScaledSource_conjugation_eq (L : ℝ) [Fact (0 < L)] (f : EuclideanRealL2) :
    unitTorusL2Conjugation (rareUnitScaledSource L f) = rareUnitScaledSource L f := by
  let g := (rareTorusRescaling L).symm (rareCenteredComplexRestriction L f)
  have hg : rareTorusRescaling L g = rareCenteredComplexRestriction L f :=
    (rareTorusRescaling L).apply_symm_apply _
  have hgC : unitTorusL2Conjugation g = g := by
    apply (rareTorusRescaling L).injective
    apply Lp.ext
    have hC : ⇑(rareTorusRescaling L g) =ᵐ[(volume : Measure (PAMTorus L))]
        fun x => (rareCenteredTorusRestriction L f x : ℂ) := by
      rw [hg]
      exact Complex.ofRealCLM.coeFn_compLpL _
    filter_upwards [rareTorusRescaling_conjugation_coe L g,hC] with x hx hx'
    exact hx.trans (by rw [hx',Complex.conj_ofReal])
  change unitTorusL2Conjugation (((L^2:ℝ):ℂ) • g) = ((L^2:ℝ):ℂ) • g
  rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,hgC]

private theorem screenedInverse_conjugation_commutes_of_real {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U*cutoffGreen m τ hm hτ))
    (hU : ∀ x, unitTorusL2Conjugation (U x) = U (unitTorusL2Conjugation x)) (u : UnitTorusL2) :
    unitTorusL2Conjugation (screenedInverse m τ hm hτ U u) =
      screenedInverse m τ hm hτ U (unitTorusL2Conjugation u) := by
  rw [screenedInverse_eq_cutoff_add_effective hm hτ hInv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,map_add,
    cutoffGreen_conjugation_commutes hm hτ,effectivePotential_conjugation_commutes hm hτ hInv hU]

set_option maxHeartbeats 1800000 in
private theorem rareCenteredUnitRealification_scaledSource_apply (L : ℝ) [Fact (0 < L)]
    (R : UnitTorusOperator) (f : EuclideanRealL2) :
    rareCenteredUnitRealification L (R (rareUnitScaledSource L f)) =
      rareCenteredRealize (((L^2:ℝ):ℂ) • rareTransportOperator L R) f := by
  let J := rareTorusRescaling L
  let E := centeredTorusL2Embedding L
  let C := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))
  let g := J.symm (rareCenteredComplexRestriction L f)
  have hg : J g = rareTorusComplexify L (rareCenteredTorusRestriction L f) := J.apply_symm_apply _
  have hRestrict : rareTorusComplexify L (E.toContinuousLinearMap.adjoint f) = J g := by
    change rareTorusComplexify L ((centeredTorusL2Embedding L).toContinuousLinearMap.adjoint f) = J g
    rw [← rareCenteredTorusRestriction_eq_adjoint L]
    exact hg.symm
  have hTransport : (((L^2:ℝ):ℂ) • rareTransportOperator L R)
      (rareTorusComplexify L (E.toContinuousLinearMap.adjoint f)) =
      J (R (((L^2:ℝ):ℂ) • g)) := by
    rw [hRestrict,ContinuousLinearMap.smul_apply,rareTransportOperator_apply,map_smul,map_smul]
  exact congrArg (fun w : PhysicalTorusL2 L => E (C w)) hTransport.symm

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
/-- The tested equation holds eventually in the iterated limit on the
actual physical inverse sequence. The later potential occurs as the
centered transport of the original difference of screened potentials. -/
theorem RareRayleighScales.eventually_centered_exact_finite_tested_equation (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα₀ : 0 < α) (hα : α < 1)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (b : ℕ) (f k : RareWeakPDETest) :
    let A (j n : ℕ) := (U j n).operator (ω n)
    let u (n : ℕ) := d.centeredInverse hm A b n f.asLp
    let fL (n : ℕ) := @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) f.asLp)
    let S := d.centeredMarkedSmoothing hα₀
    let Cₗ (n : ℕ) := d.centeredCorrection hm b n
    let Bₗ (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A j n-A b n))
    let Wₗ := d.centeredMarkedResponse hm hα₀ A
    let Tₗ (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα₀.le (d.hτ₀ j n) (A j n))
    let Hₗ (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareTorusCompensatedHeat (d.L n) (d.hL₀ n) α (d.mass m n) (d.s j n) hα (d.s_pos j n))
    ∀ᶠ p in rareIteratedLimit,
      ⟪S p.1 p.2 k.negativeLaplacianAsLp,u p.2⟫_ℝ + d.mass m p.2*⟪S p.1 p.2 k.asLp,u p.2⟫_ℝ +
        ⟪S p.1 p.2 k.asLp,Cₗ p.2 (u p.2)⟫_ℝ =
      ⟪S p.1 p.2 k.asLp,fL p.2⟫_ℝ - ⟪Wₗ p k.asLp,Bₗ p.1 p.2 (u p.2)⟫_ℝ +
        ⟪Tₗ p.1 p.2 k.asLp,Hₗ p.1 p.2 (u p.2)⟫_ℝ +
          ⟪Wₗ p k.asLp-S p.1 p.2 k.asLp,fL p.2-Cₗ p.2 (u p.2)⟫_ℝ := by
  intro A u fL S Cₗ Bₗ Wₗ Tₗ Hₗ
  apply Filter.eventually_curry_iff.2
  refine .of_forall fun j => (eventually_support_subset_rareCenteredOpenCell d.hL k).mono fun n hn => ?_
  letI : Fact (0 < d.L n) := d.hL₀ n
  have hInv (i : ℕ) : IsUnit (1-A i n*cutoffGreen m (d.τ i n) hm (d.hτ₀ i n)) := by
    refine screenedFactor_isUnit_of_positive_gap hm (d.hτ₀ i n) (div_pos hδ (d.hτ₀ i n))
      (A i n) ((U i n).operator_inner_symmetric (ω n)) fun v => ?_
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ i n).le] using hGap i n v
  let R := screenedInverse m (d.τ b n) hm (d.hτ₀ b n) (A b n)
  let fUnit := rareUnitScaledSource (d.L n) f.asLp
  have hR : IsDomainInverse (screenedOperator m (d.τ b n) hm (d.hτ₀ b n) (A b n)) R :=
    screenedInverse_isDomainInverse hm (d.hτ₀ b n) (hInv b)
  let v : UnitTorusDomain := ⟨R fUnit,hR.inDomain fUnit⟩
  have hEq : screenedOperator m (d.τ b n) hm (d.hτ₀ b n) (A b n) v = fUnit :=
    hR.apply_inverse fUnit
  have hv : unitTorusL2Conjugation (v : UnitTorusL2) = v := by
    change unitTorusL2Conjugation (R fUnit) = R fUnit
    have h := screenedInverse_conjugation_commutes_of_real hm (d.hτ₀ b n) (hInv b)
      ((U b n).operator_conjugation_commutes (ω n)) fUnit
    change unitTorusL2Conjugation (R fUnit) = R (unitTorusL2Conjugation fUnit) at h
    have hF : unitTorusL2Conjugation fUnit = fUnit := rareUnitScaledSource_conjugation_eq (d.L n) f.asLp
    exact h.trans (congrArg R hF)
  have hu : rareCenteredUnitRealification (d.L n) v = u n :=
    rareCenteredUnitRealification_scaledSource_apply (d.L n) R f.asLp
  have h := rareCentered_exact_finite_tested_equation (d.L n) hm hα₀ hα (d.hτ₀ j n) (d.hτ₀ b n)
    (A j n) (A b n) (hInv j) ((U j n).operator_inner_symmetric (ω n))
    ((U j n).operator_conjugation_commutes (ω n)) v f.asLp k hn hv hEq
  change ⟪S j n k.negativeLaplacianAsLp,rareCenteredUnitRealification (d.L n) v⟫_ℝ +
    d.mass m n*⟪S j n k.asLp,rareCenteredUnitRealification (d.L n) v⟫_ℝ +
    ⟪S j n k.asLp,Cₗ n (rareCenteredUnitRealification (d.L n) v)⟫_ℝ =
      ⟪S j n k.asLp,fL n⟫_ℝ - ⟪Wₗ (j,n) k.asLp,Bₗ j n (rareCenteredUnitRealification (d.L n) v)⟫_ℝ +
        ⟪Tₗ j n k.asLp,Hₗ j n (rareCenteredUnitRealification (d.L n) v)⟫_ℝ +
          ⟪Wₗ (j,n) k.asLp-S j n k.asLp,fL n-Cₗ n (rareCenteredUnitRealification (d.L n) v)⟫_ℝ at h
  rw [hu] at h
  exact h

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3500 in
/-- The finite weak equation in the bounded microscopic zoom, where the
test pairs with the original multiplier at the observation endpoint. -/
theorem RareRayleighScales.eventually_centered_exact_ordinary_unsmoothed_equation (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (j : ℕ)
    (hGap : ∀ n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (f k : RareWeakPDETest) :
    let A (i n : ℕ) := (U i n).operator (ω n)
    let y (n : ℕ) := d.centeredInverse hm A j n f.asLp
    let fL (n : ℕ) := @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) f.asLp)
    let V (n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A j n))
    ∀ᶠ n in atTop, ⟪k.negativeLaplacianAsLp,y n⟫_ℝ + d.mass m n*⟪k.asLp,y n⟫_ℝ +
        ⟪k.asLp,d.centeredCorrection hm j n (y n)⟫_ℝ - ⟪k.asLp,V n (y n)⟫_ℝ =
      ⟪k.asLp,fL n⟫_ℝ := by
  intro A y fL V
  filter_upwards [eventually_support_subset_rareCenteredOpenCell d.hL k,
    eventually_support_subset_rareCenteredOpenCell d.hL k.laplacianTest] with n hk hΔ
  let L := d.L n
  letI : Fact (0 < L) := d.hL₀ n
  let E := rareCenteredUnitRealification L
  let c := d.baseline n
  let τ := d.τ j n
  let hτ := d.hτ₀ j n
  let Q := freeCorrection m τ hm hτ
  have hInv : IsUnit (1-A j n*cutoffGreen m τ hm hτ) := by
    refine screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ)
      (A j n) ((U j n).operator_inner_symmetric (ω n)) fun v ↦ ?_
    simpa only [physicalScreeningGapAt,Real.sq_sqrt hτ.le] using hGap n v
  let R := screenedInverse m τ hm hτ (A j n)
  let fUnit := rareUnitScaledSource L f.asLp
  have hR : IsDomainInverse (screenedOperator m τ hm hτ (A j n)) R :=
    screenedInverse_isDomainInverse hm hτ hInv
  let u : UnitTorusDomain := ⟨R fUnit,hR.inDomain fUnit⟩
  have hu : unitTorusL2Conjugation (u : UnitTorusL2) = u := by
    change unitTorusL2Conjugation (R fUnit) = R fUnit
    exact (screenedInverse_conjugation_commutes_of_real hm hτ hInv
      ((U j n).operator_conjugation_commutes (ω n)) fUnit).trans
      (congrArg R (rareUnitScaledSource_conjugation_eq L f.asLp))
  have hy : E u = y n := rareCenteredUnitRealification_scaledSource_apply L R f.asLp
  obtain ⟨q,hq,hqRes,hqMass⟩ := exists_rareCenteredWeakPDETest_unit_domain L m hm k hk
  let F := k.negativeLaplacianAsLp + d.mass m n • k.asLp
  have hZero {v : EuclideanRealL2} {w : Coordinates 4 → ℝ} (hw : ⇑v =ᵐ[volume] w)
      (hSupp : tsupport w ⊆ rareCenteredOpenCell L) :
      ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → v x = 0 := by
    filter_upwards [hw] with x hx hOut
    rw [hx]
    by_contra hn
    exact hOut (rareCenteredOpenCell_subset L (hSupp (subset_tsupport _ hn)))
  have hK0 : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → k.asLp x = 0 :=
    hZero (MemLp.coeFn_toLp _) hk
  have hΔ0 : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → k.negativeLaplacianAsLp x = 0 :=
    hZero (MemLp.coeFn_toLp _) hΔ
  have hF0 : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → F x = 0 := by
    filter_upwards [Lp.coeFn_add k.negativeLaplacianAsLp (d.mass m n • k.asLp),
      Lp.coeFn_smul (d.mass m n) k.asLp,hK0,hΔ0] with x hx hxs hkx hΔx hOut
    change (k.negativeLaplacianAsLp + d.mass m n • k.asLp) x = 0
    rw [hx,Pi.add_apply,hxs,Pi.smul_apply,hkx hOut,hΔx hOut,smul_zero,add_zero]
  have hqK : E q = k.asLp :=
    rareCenteredUnitRealification_eq_of_rescaling_restriction L q k.asLp hqRes hK0
  have hqF : c • E (bareDomainOperator m q) = F := by
    rw [← map_smul]
    refine rareCenteredUnitRealification_eq_of_rescaling_restriction L _ F ?_ hF0
    change rareTorusRescaling L ((c:ℂ) • bareDomainOperator m q) = _
    rw [map_smul]
    exact hqMass
  have hBare : ⟪k.asLp,c • E (bareDomainOperator m u)⟫_ℝ =
      ⟪k.negativeLaplacianAsLp,y n⟫_ℝ+d.mass m n*⟪k.asLp,y n⟫_ℝ := by
    calc
      _ = c*(⟪(q : UnitTorusL2),bareDomainOperator m u⟫_ℂ).re := by
        rw [← hqK,real_inner_smul_right,rareCenteredUnitRealification_inner_left L _ _ hq]
      _ = c*(⟪bareDomainOperator m q,(u : UnitTorusL2)⟫_ℂ).re := by
        rw [bareDomainOperator_inner_symmetric m q u]
      _ = ⟪c • E (bareDomainOperator m q),E u⟫_ℝ := by
        rw [real_inner_smul_left,rareCenteredUnitRealification_inner_right L _ _ hu]
      _ = _ := by
        rw [hqF,hy]
        simp only [F,inner_add_left,real_inner_smul_left]
  have hQ : c • E (Q u) = d.centeredCorrection hm j n (y n) := by
    have hTransport : rareTorusCorrection L (d.mass m n) (d.s j n)
        (d.mass_pos hm n) (d.s_pos j n) = (c:ℂ) • rareTransportOperator L Q := by
      ext w : 1
      obtain ⟨w,rfl⟩ := (rareTorusRescaling L).surjective w
      rw [ContinuousLinearMap.smul_apply,rareTransportOperator_apply]
      exact rareTorusCorrection_rescale L hm hτ w
    change c • E (Q u) = rareCenteredRealize (rareTorusCorrection L (d.mass m n) (d.s j n)
      (d.mass_pos hm n) (d.s_pos j n)) (y n)
    rw [hTransport,← hy]
    exact (rareCenteredScale_apply L Q u hu c).symm
  have hU : c • E (A j n u) = V n (y n) := by
    change c • E (A j n u) = rareCenteredRealize ((c:ℂ) • rareTransportOperator L (A j n)) (y n)
    rw [← hy]
    exact (rareCenteredScale_apply L (A j n) u hu c).symm
  have hSource : c • E fUnit = fL n := rareCenteredUnitRealification_scaledSource L f.asLp
  have hEq : bareDomainOperator m u+Q u-A j n u = fUnit := hR.apply_inverse fUnit
  have h := congrArg (fun w : UnitTorusL2 ↦ ⟪k.asLp,c • E w⟫_ℝ) hEq
  simpa only [map_sub,map_add,smul_sub,smul_add,inner_sub_right,inner_add_right,hBare,hQ,hU,hSource] using h

end
end FixedMass
