import FixedMass.RareRayleighBoundedZoomPhysical
import FixedMass.RareRayleighRealParts

/-! Bounded-zoom coercivity extends from real smooth tests to the
full closed Dirichlet Rayleigh domain. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

private theorem rareFreeCorrection_mode {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (k : Grid 4) :
    freeCorrection m τ hm hτ (torusOperatorMode 1 k) =
      (correctionSymbol τ (massiveFrequency m k) : ℂ) • torusOperatorMode 1 k := by
  let e := torusOperatorFourierBasis 1
  rw [← torusOperatorFourierBasis_apply]
  apply e.repr.injective
  ext i
  simp only [e,freeCorrection_repr,HilbertBasis.repr_self,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,lp.coeFn_single]
  by_cases h : i = k
  · subst i
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem rareFreeCorrection_conj {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (f : UnitTorusL2) :
    unitTorusL2Conjugation (freeCorrection m τ hm hτ f) =
      freeCorrection m τ hm hτ (unitTorusL2Conjugation f) := by
  let e := torusOperatorFourierBasis 1
  let K := freeCorrection m τ hm hτ
  let J := unitTorusL2Conjugation
  have h₁ := ((e.hasSum_repr f).mapL (K.restrictScalars ℝ)).mapL J
  have h₂ := ((e.hasSum_repr f).mapL J).mapL (K.restrictScalars ℝ)
  apply HasSum.unique h₁
  convert h₂ using 1
  ext k : 1
  change J (K (e.repr f k • e k)) = K (J (e.repr f k • e k))
  rw [show e k = torusOperatorMode 1 k from torusOperatorFourierBasis_apply k]
  simp only [K,J,map_smul,unitTorusL2Conjugation_smul,rareFreeCorrection_mode,
    unitTorusL2Conjugation_mode,Complex.conj_ofReal]
  have h : massiveFrequency m (-k) = massiveFrequency m k := by
    simp only [massiveFrequency,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,
      Int.cast_neg,mul_neg,neg_sq]
  rw [h]

private theorem rareMultiplication_conj (A : UnitTorusOperator) (a : UnitTorus → ℝ)
    (ha : ∀ u, ⇑(A u) =ᵐ[(volume : Measure UnitTorus)] fun z => (a z : ℂ)*u z)
    (u : UnitTorusL2) :
    unitTorusL2Conjugation (A u) = A (unitTorusL2Conjugation u) := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (A u),unitTorusL2Conjugation_coe u,
    ha u,ha (unitTorusL2Conjugation u)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄,h₂,map_mul,Complex.conj_ofReal]

theorem rareGraphScreenedEnergy_split {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator)
    (hU : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f))
    (p : UnitTorusH1Ambient) :
    let pr : UnitTorusH1Ambient := (rareRayleighL2Part rareRayleighRe p.1,
      fun j => rareRayleighL2Part rareRayleighRe (p.2 j))
    let pi : UnitTorusH1Ambient := (rareRayleighL2Part rareRayleighIm p.1,
      fun j => rareRayleighL2Part rareRayleighIm (p.2 j))
    graphScreenedEnergy m τ hm hτ U p =
      graphScreenedEnergy m τ hm hτ U pr + graphScreenedEnergy m τ hm hτ U pi := by
  intro pr pi
  have hA (f : UnitTorusL2) : unitTorusL2Conjugation ((freeCorrection m τ hm hτ-U) f) =
    (freeCorrection m τ hm hτ-U) (unitTorusL2Conjugation f) := by
    simp only [ContinuousLinearMap.sub_apply,map_sub,rareFreeCorrection_conj hm hτ,hU]
  have h := rareRayleigh_inner_split (freeCorrection m τ hm hτ-U) hA p.1
  have h0 := rareRayleigh_norm_sq_split p.1
  have hG (j : Fin 4) := rareRayleigh_norm_sq_split (p.2 j)
  have hs : (∑ j : Fin 4, ‖p.2 j‖ ^ (2 : ℕ)) =
      (∑ j : Fin 4, ‖pr.2 j‖ ^ (2 : ℕ)) + ∑ j : Fin 4, ‖pi.2 j‖ ^ (2 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hG j
  change (⟪p.1,(freeCorrection m τ hm hτ-U) p.1⟫_ℂ).re =
    (⟪pr.1,(freeCorrection m τ hm hτ-U) pr.1⟫_ℂ).re +
      (⟪pi.1,(freeCorrection m τ hm hτ-U) pi.1⟫_ℂ).re at h
  change ‖p.1‖ ^ (2 : ℕ) = ‖pr.1‖ ^ (2 : ℕ)+‖pi.1‖ ^ (2 : ℕ) at h0
  unfold graphScreenedEnergy graphFreeEnergy
  rw [h,hs,h0]
  ring

theorem rareRayleigh_boundedZoom_physical_dirichlet
    (hTalenti : TalentiSharpSobolev4) {L r strength ν m err : ℝ} [Fact (0 < L)]
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hm : 0 < m) (hr : r < 1/2) (U B : UnitTorusOperator) (a : UnitTorus → ℝ)
    (hU : ∀ f, ⇑(U f) =ᵐ[(volume : Measure UnitTorus)] fun z => (a z : ℂ)*f z)
    (hB : ∀ f, 0 ≤ (⟪f,B f⟫_ℂ).re)
    (hBConj : ∀ f, unitTorusL2Conjugation (B f) = B (unitTorusL2Conjugation f))
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    (hCost : (∫ x, (h x) ^ 2) ≤ 2*ldBudget strength ν 0*varianceFlow strength 0)
    (hNear : ∀ x ∈ Metric.closedBall (0 : Coordinates 4) (L*r),
      (L^2)⁻¹*a (rareTorusDilation L (torusProjection4 L x)) ≤ h x+err)
    {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusH10 (Metric.closedBall 0 r)) :
    let b := ((L^2)⁻¹ : ℝ)
    let hb : 0 < b := inv_pos.mpr (sq_pos_of_pos (Fact.out : 0 < L))
    (1-Real.sqrt (1-ν)-err)*‖p.1‖ ^ (2 : ℕ) ≤ b * graphScreenedEnergy m b hm hb (U-B) p := by
  intro b hb
  let κ := 1-Real.sqrt (1-ν)-err
  let left (q : UnitTorusH1Ambient) := κ*‖q.1‖ ^ (2 : ℕ)
  let right (q : UnitTorusH1Ambient) := b*graphScreenedEnergy m b hm hb (U-B) q
  have hClosed : IsClosed {q | left q ≤ right q} := isClosed_le
    (continuous_const.mul (continuous_fst.norm.pow 2))
    (continuous_const.mul (continuous_graphScreenedEnergy m b hm hb (U-B)))
  have hAll : unitTorusH10 (torusProjection4 1 '' Metric.closedBall 0 r) ⊆ {q | left q ≤ right q} := by
    apply closure_minimal _ hClosed
    rintro q ⟨F,hSmooth,hF,rfl⟩
    let Fr := rareRayleighSmoothPart rareRayleighRe F
    let Fi := rareRayleighSmoothPart rareRayleighIm F
    let Gr := unitTorusSmoothGraph Fr (rareRayleighSmoothPart_contDiff rareRayleighRe hSmooth)
    let Gi := unitTorusSmoothGraph Fi (rareRayleighSmoothPart_contDiff rareRayleighIm hSmooth)
    let G := unitTorusSmoothGraph F hSmooth
    have hR : left Gr ≤ right Gr := rareRayleigh_boundedZoom_physical_smooth
      hTalenti hstrength hcrit hν hν₁ hm hr U B a
      (rareRayleighSmoothPart_contDiff rareRayleighRe hSmooth)
      ((rareRayleighSmoothPart_support rareRayleighRe F).trans hF) (fun _ => rfl)
      (hU _) (hB _) h hh hCost hNear
    have hI : left Gi ≤ right Gi := rareRayleigh_boundedZoom_physical_smooth
      hTalenti hstrength hcrit hν hν₁ hm hr U B a
      (rareRayleighSmoothPart_contDiff rareRayleighIm hSmooth)
      ((rareRayleighSmoothPart_support rareRayleighIm F).trans hF) (fun _ => rfl)
      (hU _) (hB _) h hh hCost hNear
    have hGr := rareRayleighSmoothPart_graph rareRayleighRe hSmooth
    have hGi := rareRayleighSmoothPart_graph rareRayleighIm hSmooth
    have hComm (f : UnitTorusL2) : unitTorusL2Conjugation ((U-B) f) =
        (U-B) (unitTorusL2Conjugation f) := by
      simp only [ContinuousLinearMap.sub_apply,map_sub,rareMultiplication_conj U a hU,hBConj]
    have hE := rareGraphScreenedEnergy_split hm hb (U-B) hComm G
    rw [← hGr,← hGi] at hE
    change graphScreenedEnergy m b hm hb (U-B) G =
      graphScreenedEnergy m b hm hb (U-B) Gr + graphScreenedEnergy m b hm hb (U-B) Gi at hE
    have hN := rareRayleigh_norm_sq_split G.1
    have hGr₀ : Gr.1 = rareRayleighL2Part rareRayleighRe G.1 := congrArg Prod.fst hGr
    have hGi₀ : Gi.1 = rareRayleighL2Part rareRayleighIm G.1 := congrArg Prod.fst hGi
    rw [← hGr₀,← hGi₀] at hN
    change left G ≤ right G
    dsimp only [left,right] at hR hI ⊢
    rw [hN,hE]
    linarith only [hR,hI]
  rw [rareProjection_image_closedBall hr] at hAll
  exact hAll hp

end FixedMass
