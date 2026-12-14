import FixedMass.RareRayleighChartGradient
import FixedMass.PhysicalEffectiveKernelReal

/-! The complex local Rayleigh energy splits into the real and
imaginary smooth tests for real multiplication potentials. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def rareRayleighRe : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

def rareRayleighIm : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM

def rareRayleighSmoothPart (A : ℂ →L[ℝ] ℂ) (F : C(UnitTorus, ℂ)) : C(UnitTorus, ℂ) :=
  ⟨A ∘ F, A.continuous.comp F.continuous⟩

theorem rareRayleighSmoothPart_contDiff (A : ℂ →L[ℝ] ℂ) {F : C(UnitTorus, ℂ)}
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) :
    ContDiff ℝ ∞ (fun x => rareRayleighSmoothPart A F (torusProjection4 1 x)) :=
  A.contDiff.comp hF

theorem rareRayleighSmoothPart_support (A : ℂ →L[ℝ] ℂ) (F : C(UnitTorus, ℂ)) :
    tsupport (rareRayleighSmoothPart A F : UnitTorus → ℂ) ⊆ tsupport (F : UnitTorus → ℂ) := by
  apply closure_mono
  intro x hx hzero
  apply hx
  change A (F x) = 0
  rw [hzero,map_zero]

def rareRayleighL2Part (A : ℂ →L[ℝ] ℂ) : UnitTorusL2 →L[ℝ] UnitTorusL2 :=
  A.compLpL 2 (volume : Measure UnitTorus)

theorem rareRayleighL2Part_coe (A : ℂ →L[ℝ] ℂ) (u : UnitTorusL2) :
    ⇑(rareRayleighL2Part A u) =ᵐ[(volume : Measure UnitTorus)] fun x => A (u x) :=
  A.coeFn_compLpL u

theorem rareRayleighSmoothPart_graph (A : ℂ →L[ℝ] ℂ) {F : C(UnitTorus, ℂ)}
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) :
    unitTorusSmoothGraph (rareRayleighSmoothPart A F) (rareRayleighSmoothPart_contDiff A hF) =
      (rareRayleighL2Part A (unitTorusSmoothGraph F hF).1,
        fun j => rareRayleighL2Part A ((unitTorusSmoothGraph F hF).2 j)) := by
  apply Prod.ext
  · let G := rareRayleighSmoothPart A F
    change torusInitialDataL2 G = rareRayleighL2Part A (torusInitialDataL2 F)
    have hFcoe : ⇑(torusInitialDataL2 F) =ᵐ[(volume : Measure UnitTorus)] F := ContinuousMap.coeFn_toLp _ F
    have hGcoe : ⇑(torusInitialDataL2 G) =ᵐ[(volume : Measure UnitTorus)] G := ContinuousMap.coeFn_toLp _ G
    apply Lp.ext
    filter_upwards [hFcoe,hGcoe,rareRayleighL2Part_coe A (torusInitialDataL2 F)] with x hx hy hz
    rw [hy,hz,hx]
    rfl
  · funext j
    let G := rareRayleighSmoothPart A F
    let hG := rareRayleighSmoothPart_contDiff A hF
    change unitCutoffJetL2 G hG j 1 = rareRayleighL2Part A (unitCutoffJetL2 F hF j 1)
    apply Lp.ext
    filter_upwards [unitCutoffJetL2_coe F hF j 1,unitCutoffJetL2_coe G hG j 1,
      rareRayleighL2Part_coe A (unitCutoffJetL2 F hF j 1)] with x hx hy hz
    rw [hy,hz,hx]
    let y := torusRepresentative4 1 x
    let f (z : Coordinates 4) := F (torusProjection4 1 z)
    change fderiv ℝ (A ∘ f) y (Pi.single j 1) = A (fderiv ℝ f y (Pi.single j 1))
    exact congrArg (· (Pi.single j 1)) (A.hasFDerivAt.comp y ((hF.differentiable (by simp) y).hasFDerivAt)).fderiv

theorem rareRayleighL2_re_im (f : UnitTorusL2) :
    f = rareRayleighL2Part rareRayleighRe f + Complex.I • rareRayleighL2Part rareRayleighIm f := by
  apply Lp.ext
  filter_upwards [rareRayleighL2Part_coe rareRayleighRe f,rareRayleighL2Part_coe rareRayleighIm f,
    Lp.coeFn_add (rareRayleighL2Part rareRayleighRe f) (Complex.I • rareRayleighL2Part rareRayleighIm f),
    Lp.coeFn_smul Complex.I (rareRayleighL2Part rareRayleighIm f)] with x hx hy hz ht
  rw [hz,Pi.add_apply,ht,Pi.smul_apply,hx,hy]
  change f x = ((f x).re : ℂ)+Complex.I*((f x).im : ℂ)
  exact (Complex.re_add_im (f x)).symm.trans (congrArg (((f x).re : ℂ)+·) (mul_comm _ _))

theorem rareRayleighL2Part_conj (f : UnitTorusL2) :
    unitTorusL2Conjugation (rareRayleighL2Part rareRayleighRe f) = rareRayleighL2Part rareRayleighRe f ∧
      unitTorusL2Conjugation (rareRayleighL2Part rareRayleighIm f) = rareRayleighL2Part rareRayleighIm f := by
  constructor
  · apply Lp.ext
    filter_upwards [unitTorusL2Conjugation_coe (rareRayleighL2Part rareRayleighRe f),
      rareRayleighL2Part_coe rareRayleighRe f] with x hx hy
    rw [hx,hy]
    exact Complex.conj_ofReal _
  · apply Lp.ext
    filter_upwards [unitTorusL2Conjugation_coe (rareRayleighL2Part rareRayleighIm f),
      rareRayleighL2Part_coe rareRayleighIm f] with x hx hy
    rw [hx,hy]
    exact Complex.conj_ofReal _

theorem rareRayleigh_inner_im_zero_of_conj {u v : UnitTorusL2}
    (hu : unitTorusL2Conjugation u = u) (hv : unitTorusL2Conjugation v = v) :
    (⟪u,v⟫_ℂ).im = 0 := by
  have h := inner_unitTorusL2Conjugation u v
  rw [hu,hv] at h
  have hh := congrArg Complex.im h
  rw [Complex.conj_im] at hh
  linarith

theorem rareRayleigh_inner_split (A : UnitTorusOperator)
    (hA : ∀ f, unitTorusL2Conjugation (A f) = A (unitTorusL2Conjugation f))
    (f : UnitTorusL2) :
    let r := rareRayleighL2Part rareRayleighRe f
    let i := rareRayleighL2Part rareRayleighIm f
    (⟪f,A f⟫_ℂ).re = (⟪r,A r⟫_ℂ).re+(⟪i,A i⟫_ℂ).re := by
  intro r i
  have hr : unitTorusL2Conjugation r = r := (rareRayleighL2Part_conj f).1
  have hi : unitTorusL2Conjugation i = i := (rareRayleighL2Part_conj f).2
  have hAr : unitTorusL2Conjugation (A r) = A r := (hA r).trans (congrArg A hr)
  have hAi : unitTorusL2Conjugation (A i) = A i := (hA i).trans (congrArg A hi)
  have h₁ := rareRayleigh_inner_im_zero_of_conj hr hAi
  have h₂ := rareRayleigh_inner_im_zero_of_conj hi hAr
  calc
    _ = (⟪r + Complex.I • i,A (r + Complex.I • i)⟫_ℂ).re := by
      exact congrArg (fun u => (⟪u,A u⟫_ℂ).re) (rareRayleighL2_re_im f)
    _ = _ := by
      simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
        Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.I_re,Complex.I_im,h₁,h₂]
      ring

theorem rareRayleigh_norm_sq_split (f : UnitTorusL2) :
    ‖f‖ ^ (2 : ℕ) = ‖rareRayleighL2Part rareRayleighRe f‖ ^ (2 : ℕ) +
      ‖rareRayleighL2Part rareRayleighIm f‖ ^ (2 : ℕ) := by
  have h := rareRayleigh_inner_split 1 (fun _ => rfl) f
  have hr := norm_sq_eq_re_inner (𝕜 := ℂ) (rareRayleighL2Part rareRayleighRe f)
  have hi := norm_sq_eq_re_inner (𝕜 := ℂ) (rareRayleighL2Part rareRayleighIm f)
  have hf := norm_sq_eq_re_inner (𝕜 := ℂ) f
  change ‖f‖ ^ (2 : ℕ) = (⟪f,f⟫_ℂ).re at hf
  change ‖rareRayleighL2Part rareRayleighRe f‖ ^ (2 : ℕ) =
    (⟪rareRayleighL2Part rareRayleighRe f,rareRayleighL2Part rareRayleighRe f⟫_ℂ).re at hr
  change ‖rareRayleighL2Part rareRayleighIm f‖ ^ (2 : ℕ) =
    (⟪rareRayleighL2Part rareRayleighIm f,rareRayleighL2Part rareRayleighIm f⟫_ℂ).re at hi
  rw [hf,hr,hi]
  simpa only [ContinuousLinearMap.one_apply] using h

end FixedMass
