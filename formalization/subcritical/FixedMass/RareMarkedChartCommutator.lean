import FixedMass.RareMarkedCommutator
import FixedMass.RareMarkedChartDomain

/-! The cutoff commutator for fixed smooth compact tests in the expanding
physical chart, with error of order (Lr)+(Lr)². -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

def rareSmoothProbeL2Size (f : Coordinates 4 → ℂ) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖^2)

theorem rareSmoothProbeL2Size_nonneg (f : Coordinates 4 → ℂ) : 0 ≤ rareSmoothProbeL2Size f :=
  Real.sqrt_nonneg _

theorem rareCenteredSmoothPeriodization_l2_norm (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → ℂ} (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) :
    ‖torusInitialDataL2 (rareCenteredSmoothPeriodization L hf hFc hSupp)‖ = rareSmoothProbeL2Size f := by
  have h := rareCenteredSmoothPeriodization_l2_norm_sq L hf hFc hSupp
  exact (Real.sqrt_sq (norm_nonneg _) |>.symm).trans (congrArg Real.sqrt h)

theorem exists_rareSmoothUnitDomain_norm (L m : ℝ) [Fact (0 < L)] (hL₁ : 1 ≤ L) (hm : 0 < m)
    {f : Coordinates 4 → ℂ} (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) :
    let F := rareCenteredSmoothPeriodization L hf hFc hSupp
    ∃ v : UnitTorusDomain, rareTorusRescaling L (v : UnitTorusL2) = torusInitialDataL2 F ∧
      ‖(v : UnitTorusL2)‖ = rareSmoothProbeL2Size f ∧
      ‖bareDomainOperator m v‖ ≤ L^2*(rareSmoothProbeL2Size (rareNegativeLaplacianComplex f)+
        m*rareSmoothProbeL2Size f) := by
  intro F
  let g := rareNegativeLaplacianComplex f
  have hg := contDiff_rareNegativeLaplacianComplex hf
  have hgs := tsupport_rareNegativeLaplacianComplex_subset hf
  have hgc : HasCompactSupport g := hFc.of_isClosed_subset isClosed_closure hgs
  let G := rareCenteredSmoothPeriodization L hg hgc (hgs.trans hSupp)
  let m' := m/L^2
  obtain ⟨u,hu,hMass⟩ := rareCenteredSmoothPeriodization_free_domain L m' hf hFc hSupp
  obtain ⟨v,hv,hD⟩ := exists_rareUnitDomainOfRescaled L m hm u
  have hNormF : ‖torusInitialDataL2 F‖ = rareSmoothProbeL2Size f :=
    rareCenteredSmoothPeriodization_l2_norm L hf hFc hSupp
  have hNormG : ‖torusInitialDataL2 G‖ = rareSmoothProbeL2Size g :=
    rareCenteredSmoothPeriodization_l2_norm L hg hgc (hgs.trans hSupp)
  have hV : rareTorusRescaling L (v : UnitTorusL2) = torusInitialDataL2 F := hv.trans hu
  refine ⟨v,hV,(LinearIsometryEquiv.norm_map _ _).symm.trans ((congrArg norm hV).trans hNormF),?_⟩
  have hm' : 0 ≤ m' := by dsimp [m']; positivity
  have hm₁ : m' ≤ m := div_le_self hm.le (one_le_pow₀ hL₁)
  rw [← (rareTorusRescaling L).norm_map (bareDomainOperator m v),hD,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg L)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg L)
  change rareTorusMassive L m' u = torusInitialDataL2 G+(m' : ℂ) • torusInitialDataL2 F at hMass
  rw [hMass]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hm',hNormF,hNormG]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hm₁ (rareSmoothProbeL2Size_nonneg _)) _

theorem exists_physical_marked_chart_commutator_bound {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (χ f : Coordinates 4 → ℂ) (hχs : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hReal : ∀ x, conj (χ x) = χ x)
    (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {L : ℝ} [Fact (0 < L)],
      1 ≤ L → ∀ (hχSupp : tsupport χ ⊆ rareCenteredOpenCell L)
      (hfSupp : tsupport f ⊆ rareCenteredOpenCell L)
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let W := (1+K*effectivePotential K (U.operator sample))*terminalSmoothing α (r^2) hα.le (pow_pos hr 2)
      let P := rareTransportOperator L W
      let M := torusMultiplication (rareCenteredSmoothPeriodization L hχs hχc hχSupp)
      let k := torusInitialDataL2 (rareCenteredSmoothPeriodization L hf hFc hfSupp)
      ‖M (P k)-P (M k)‖ ≤ C*((L*r)^2+L*r) := by
  obtain ⟨B,hB,hMarked⟩ := exists_physical_marked_commutator_smooth_bound hm hδ hα
  obtain ⟨A,hA⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous (hχs.continuous_fderiv (by simp))
  obtain ⟨Z,hZ⟩ := hχc.exists_bound_of_continuous hχs.continuous
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hZ₀ : 0 ≤ Z := (norm_nonneg _).trans (hZ 0)
  let A' : ℝ≥0 := ⟨A,hA₀⟩
  let g := χ*f
  have hg : ContDiff ℝ ∞ g := hχs.mul hf
  have hgs : tsupport g ⊆ tsupport f := closure_mono fun x hx => by
    change χ x*f x ≠ 0 at hx
    exact (mul_ne_zero_iff.mp hx).2
  have hgc : HasCompactSupport g := hFc.of_isClosed_subset isClosed_closure hgs
  let N := rareSmoothProbeL2Size (rareNegativeLaplacianComplex f)+m*rareSmoothProbeL2Size f
  let N' := rareSmoothProbeL2Size (rareNegativeLaplacianComplex g)+m*rareSmoothProbeL2Size g
  have hN : 0 ≤ N := add_nonneg (rareSmoothProbeL2Size_nonneg _) (mul_nonneg hm.le (rareSmoothProbeL2Size_nonneg _))
  have hN' : 0 ≤ N' := add_nonneg (rareSmoothProbeL2Size_nonneg _) (mul_nonneg hm.le (rareSmoothProbeL2Size_nonneg _))
  let C := (Z*N+N')/δ+B*A*rareSmoothProbeL2Size f
  have hC : 0 ≤ C := add_nonneg (div_nonneg (add_nonneg (mul_nonneg hZ₀ hN) hN') hδ.le)
    (mul_nonneg (mul_nonneg hB hA₀) (rareSmoothProbeL2Size_nonneg _))
  refine ⟨C,hC,?_⟩
  intro Ω _ L _ hL₁ hχSupp hfSupp r hr hr₁ hSmall U sample hGap K W P M k
  have hL : 0 < L := Fact.out
  let S := rareTorusRescaling L
  let X := rareCenteredSmoothPeriodization L hχs hχc hχSupp
  let F := rareCenteredSmoothPeriodization L hf hFc hfSupp
  let G := rareCenteredSmoothPeriodization L hg hgc (hgs.trans hfSupp)
  let X₁ := rareUnitTorusCutoff L X
  let M₁ := torusMultiplication X₁
  have hXreal (x : UnitTorus) : conj (X₁ x) = X₁ x :=
    hReal (rareCenteredRepresentative L (rareTorusExpansion L x))
  have hXlip : LipschitzWith (A'*Real.toNNReal L) X₁ :=
    rareUnitTorusCutoff_lipschitz hχs hχc (K := A') hA L hχSupp
  have hM₁ : ‖M₁‖ ≤ Z := by
    refine (torusMultiplication_norm_le X₁).trans ((ContinuousMap.norm_le _ hZ₀).2 fun x => ?_)
    exact hZ (rareCenteredRepresentative L (rareTorusExpansion L x))
  obtain ⟨u,hu,huNorm,huD⟩ := exists_rareSmoothUnitDomain_norm L m hL₁ hm hf hFc hfSupp
  obtain ⟨z,hz,_,hzD⟩ := exists_rareSmoothUnitDomain_norm L m hL₁ hm hg hgc (hgs.trans hfSupp)
  have hMul : X*F = G := by ext x; rfl
  have hz' : (z : UnitTorusL2) = M₁ (u : UnitTorusL2) := by
    apply S.injective
    rw [hz,rareUnitTorusCutoff_rescale,hu,torusInitialDataL2_mul_cutoff,hMul]
  have h := hMarked hr hr₁ hSmall U sample hGap X₁ hXreal _ hXlip u z hz'
  change ‖M₁ (W u)-W (M₁ u)‖ ≤ _ at h
  have hRes : S (M₁ (W u)-W (M₁ u)) = M (P k)-P (M k) := by
    rw [map_sub]
    change S (torusMultiplication X₁ (W u))-S (W (M₁ u)) = _
    rw [rareUnitTorusCutoff_rescale,← rareTransportOperator_apply,← rareTransportOperator_apply,
      show S (u : UnitTorusL2) = k from hu,show M₁ = torusMultiplication X₁ from rfl,rareUnitTorusCutoff_rescale]
    rw [show rareTorusRescaling L (u : UnitTorusL2) = k from hu]
  rw [← hRes,S.norm_map]
  refine h.trans ?_
  have h₁ : ‖M₁‖*‖bareDomainOperator m u‖ + ‖bareDomainOperator m z‖ ≤ Z*(L^2*N)+L^2*N' :=
    add_le_add (mul_le_mul hM₁ huD (norm_nonneg _) hZ₀) hzD
  have h₂ : (r^2/δ)*(Z*(L^2*N)+L^2*N') ≤ C*(L*r)^2 := by
    rw [show (r^2/δ)*(Z*(L^2*N)+L^2*N') = ((Z*N+N')/δ)*(L*r)^2 by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hB hA₀) (rareSmoothProbeL2Size_nonneg _))) (sq_nonneg _)
  have h₃ : B*((A'*L.toNNReal : ℝ≥0) : ℝ)*r*‖(u : UnitTorusL2)‖ ≤ C*(L*r) := by
    rw [NNReal.coe_mul,Real.coe_toNNReal L hL.le,huNorm,
      show B*(↑A'*L)*r*rareSmoothProbeL2Size f = (B*A*rareSmoothProbeL2Size f)*(L*r)
        by change B*(A*L)*r*rareSmoothProbeL2Size f = _; ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (div_nonneg
      (add_nonneg (mul_nonneg hZ₀ hN) hN') hδ.le)) (mul_nonneg hL.le hr.le)
  rw [mul_add C]
  exact add_le_add ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂) h₃

end FixedMass
