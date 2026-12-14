import FixedMass.RareRayleighChartSmooth

/-! Identification of a real smooth chart lift with the actual
isometric physical rescaling. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareRayleighSmoothLift_rescale_realization {L r : ℝ} [Fact (0 < L)] (hr : r < 1/2)
    {F : C(UnitTorus, ℂ)}
    (hSmooth : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x)))
    (hF : tsupport (F : UnitTorus → ℂ) ⊆ torusProjection4 1 '' Metric.closedBall 0 r)
    (hReal : ∀ z, (F z).im = 0) :
    ∃ e : EuclideanRealL2, (⇑e =ᵐ[volume] rareRayleighSmoothLift L F) ∧
      rareTorusRescaling L (torusInitialDataL2 F) = rareCenteredComplexRestriction L e ∧
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → e x = 0) := by
  have hL : 0 < L := Fact.out
  let g := rareRayleighSmoothLift L F
  have hMem : MemLp g 2 volume := (rareRayleighSmoothLift_contDiff hL hr hSmooth hF).continuous
    |>.memLp_of_hasCompactSupport (rareRayleighSmoothLift_compactSupport hL hr hF)
  let e := hMem.toLp g
  have hE : ⇑e =ᵐ[volume] g := hMem.coeFn_toLp
  let w := torusInitialDataL2 F
  let D := rareTorusDilation L
  let X := rareCenteredRepresentative L
  have hDilation := rareTorusDilation_measurePreserving L
  have hDA : Measure.QuasiMeasurePreserving D (volume : Measure (PAMTorus L)) volume := by
    refine ⟨hDilation.measurable,?_⟩
    rw [hDilation.map_eq]
    exact Measure.smul_absolutelyContinuous
  have hRep := rareCenteredRepresentative_measurePreserving L
  have hMemCell : ∀ᵐ z ∂(volume : Measure (PAMTorus L)), X z ∈ centeredFundamentalCell4 L :=
    hRep.quasiMeasurePreserving.ae (ae_restrict_mem (centeredFundamentalCell4_measurable L))
  have hT : ⇑(rareCenteredComplexRestriction L e) =ᵐ[(volume : Measure (PAMTorus L))]
      fun z => ((e (X z)) : ℂ) :=
    (Complex.ofRealCLM.coeFn_compLpL (rareCenteredTorusRestriction L e)).trans
      ((rareCenteredTorusRestriction_coe L e).mono fun _ hz => congrArg Complex.ofReal hz)
  have hFcoe : ⇑w =ᵐ[(volume : Measure UnitTorus)] F := ContinuousMap.coeFn_toLp _ F
  refine ⟨e,hE,?_,?_⟩
  · apply Lp.ext
    filter_upwards [rareTorusRescaling_coe L w,
      hDA.ae hFcoe,
      hT,hRep.quasiMeasurePreserving.ae (ae_restrict_of_ae hE),hMemCell]
      with z h₁ h₂ h₃ h₄ h₅
    change rareTorusRescaling L w z = rareCenteredComplexRestriction L e z
    rw [h₁,h₂,h₃,h₄]
    change ((L⁻¹ ^ (2 : ℕ) : ℝ) : ℂ)*F (D z) = (g (X z) : ℂ)
    have hProjection : torusProjection4 1 (L⁻¹ • X z) = D z := by
      rw [← rareTorusDilation_projection L,torusProjection4_rareCenteredRepresentative]
    rw [show g (X z) = L⁻¹ ^ (2 : ℕ)*(F (torusProjection4 1 (L⁻¹ • X z))).re by
      exact indicator_of_mem h₅ _,hProjection,Complex.ofReal_mul]
    congr 1
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hReal (D z))
  · filter_upwards [hE] with x hx hOut
    rw [hx]
    exact indicator_of_not_mem hOut _

end FixedMass
