import FixedMass.ScreeningPhysicalDomainPatches
import FixedMass.RareMarkedTest

/-! Completion of the square in the actual Dirichlet Rayleigh form,
including the closed form domain used by the screening test. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem screenedOperator_rayleigh_square {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (u : UnitTorusDomain) (φ : UnitTorusL2) :
    let R := screenedInverse m τ hm hτ U
    let Q := screenedOperator m τ hm hτ U
    let hR := screenedInverse_isDomainInverse hm hτ hInv
    let v : UnitTorusDomain := ⟨R φ,hR.inDomain φ⟩
    (⟪(u : UnitTorusL2),Q u⟫_ℂ).re =
      2 * (⟪(u : UnitTorusL2),φ⟫_ℂ).re - (⟪φ,R φ⟫_ℂ).re +
        (⟪((u-v : UnitTorusDomain) : UnitTorusL2),Q (u-v)⟫_ℂ).re := by
  intro R Q hR v
  have hV : Q v = φ := hR.apply_inverse φ
  have hS : ⟪Q u,(v : UnitTorusL2)⟫_ℂ = ⟪(u : UnitTorusL2),Q v⟫_ℂ :=
    screenedOperator_inner_symmetric hm hτ U hU u v
  have hUV : (⟪(v : UnitTorusL2),Q u⟫_ℂ).re = (⟪(u : UnitTorusL2),φ⟫_ℂ).re := by
    rw [← Complex.conj_re (⟪(v : UnitTorusL2),Q u⟫_ℂ),inner_conj_symm,hS,hV]
  have hVV : (⟪(v : UnitTorusL2),Q v⟫_ℂ).re = (⟪φ,R φ⟫_ℂ).re := by
    rw [hV,← Complex.conj_re (⟪(v : UnitTorusL2),φ⟫_ℂ),inner_conj_symm]
  simp only [Submodule.coe_sub,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re]
  rw [hUV,hVV,hV]
  ring

private theorem screenedOperator_rayleigh_lower_of_later {m τ b c : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hb : 0 < b)
    (U B : UnitTorusOperator) (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hB : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re)
    (hGap : ∀ u : UnitTorusDomain, c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m τ hm hτ U u⟫_ℂ).re)
    (u : UnitTorusDomain) (φ : UnitTorusL2) :
    let R := screenedInverse m τ hm hτ U
    let Lη := freeCorrection m τ hm hτ
    let Lb := freeCorrection m b hm hb
    2 * (⟪(u : UnitTorusL2),φ⟫_ℂ).re - (⟪φ,R φ⟫_ℂ).re -
      (⟪(u : UnitTorusL2),(Lη-Lb) (u : UnitTorusL2)⟫_ℂ).re +
      c * ‖(u : UnitTorusL2)-R φ‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m b hm hb (U-B) u⟫_ℂ).re := by
  intro R Lη Lb
  let Q := screenedOperator m τ hm hτ U
  let hR := screenedInverse_isDomainInverse hm hτ hInv
  let v : UnitTorusDomain := ⟨R φ,hR.inDomain φ⟩
  have hSq : (⟪(u : UnitTorusL2),Q u⟫_ℂ).re =
      2 * (⟪(u : UnitTorusL2),φ⟫_ℂ).re - (⟪φ,R φ⟫_ℂ).re +
        (⟪((u-v : UnitTorusDomain) : UnitTorusL2),Q (u-v)⟫_ℂ).re :=
    screenedOperator_rayleigh_square hm hτ hInv hU u φ
  have hGap' := hGap (u-v)
  change c * ‖(u : UnitTorusL2)-R φ‖ ^ 2 ≤
    (⟪((u-v : UnitTorusDomain) : UnitTorusL2),Q (u-v)⟫_ℂ).re at hGap'
  have hLater : screenedOperator m b hm hb (U-B) u =
      Q u - (Lη-Lb) (u : UnitTorusL2) + B (u : UnitTorusL2) := by
    change bareDomainOperator m u + Lb (u : UnitTorusL2) - (U-B) (u : UnitTorusL2) =
      (bareDomainOperator m u + Lη (u : UnitTorusL2) - U (u : UnitTorusL2)) -
        (Lη-Lb) (u : UnitTorusL2) + B (u : UnitTorusL2)
    simp only [ContinuousLinearMap.sub_apply]
    abel
  rw [hLater,inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re]
  linarith only [hSq,hGap',hB (u : UnitTorusL2)]

/-- The finite inequality used in the normalized rare Rayleigh argument,
on every test in the actual closed Dirichlet form domain. -/
theorem graphScreenedEnergy_rayleigh_square_of_later {m τ b c : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hb : 0 < b)
    (U B : UnitTorusOperator) (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hB : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re)
    (hGap : ∀ u : UnitTorusDomain, c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m τ hm hτ U u⟫_ℂ).re)
    {G : Set UnitTorus} {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusH10 G) (φ : UnitTorusL2) :
    let R := screenedInverse m τ hm hτ U
    let L := freeCorrection m τ hm hτ-freeCorrection m b hm hb
    2 * (⟪p.1,φ⟫_ℂ).re - (⟪φ,R φ⟫_ℂ).re - (⟪p.1,L p.1⟫_ℂ).re +
      c * ‖p.1-R φ‖ ^ 2 ≤ graphScreenedEnergy m b hm hb (U-B) p := by
  intro R L
  let F (p : UnitTorusH1Ambient) :=
    2 * (⟪p.1,φ⟫_ℂ).re - (⟪φ,R φ⟫_ℂ).re - (⟪p.1,L p.1⟫_ℂ).re + c * ‖p.1-R φ‖ ^ 2
  let H := graphScreenedEnergy m b hm hb (U-B)
  have hF : Continuous F :=
    (((continuous_const.mul (Complex.continuous_re.comp (continuous_fst.inner continuous_const))).sub
      continuous_const).sub (Complex.continuous_re.comp (continuous_fst.inner
        (L.continuous.comp continuous_fst)))).add
      (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
  have hClosed : IsClosed {p | F p ≤ H p} := isClosed_le hF (continuous_graphScreenedEnergy m b hm hb (U-B))
  have hSubset : unitTorusH10 G ⊆ {p | F p ≤ H p} := by
    apply closure_minimal _ hClosed
    rintro q ⟨g,hg,hSupp,rfl⟩
    let u : UnitTorusDomain := ⟨torusInitialDataL2 g,unitSmooth_mem_domain g hg⟩
    have hGraph : unitTorusDomainGraph u = unitTorusSmoothGraph g hg := by
      apply Prod.ext
      · rfl
      · funext j
        exact unitDomainDerivative_unitSmooth g hg j
    change F (unitTorusSmoothGraph g hg) ≤ H (unitTorusSmoothGraph g hg)
    rw [← hGraph]
    have hEnergy : H (unitTorusDomainGraph u) =
        (⟪(u : UnitTorusL2),screenedOperator m b hm hb (U-B) u⟫_ℂ).re :=
      unitTorusDomainGraph_screenedEnergy hm hb (U-B) u
    rw [hEnergy]
    exact screenedOperator_rayleigh_lower_of_later hm hτ hb U B hInv hU hB hGap u φ
  exact hSubset hp

end FixedMass
