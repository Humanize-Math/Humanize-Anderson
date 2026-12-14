import FixedMass.RareRayleighDilationBall
import FixedMass.RareRayleighScales

/-! The Euclidean tail of a centered rescaling is bounded by the
matching physical restricted torus norm. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

set_option maxHeartbeats 850000

private theorem rareTorusRescaling_restrict_coe (L : ℝ) [Fact (0 < L)]
    (u : UnitTorusL2) {F : Set UnitTorus} (hF : MeasurableSet F) :
    ⇑(rareTorusRescaling L (restrictedTorusL2 F hF u)) =ᵐ[(volume : Measure (PAMTorus L))]
      (rareTorusDilation L ⁻¹' F).indicator (rareTorusRescaling L u) := by
  let g := restrictedTorusL2 F hF u
  let D := rareTorusDilation L
  have hg : ⇑g =ᵐ[(volume : Measure UnitTorus)] F.indicator u := MemLp.coeFn_toLp _
  have hD := rareTorusDilation_measurePreserving L
  have hDQ : Measure.QuasiMeasurePreserving D (volume : Measure (PAMTorus L)) volume := by
    refine ⟨hD.measurable,?_⟩
    rw [hD.map_eq]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [rareTorusRescaling_coe L u,rareTorusRescaling_coe L g,hDQ.ae hg] with z hu hg' hInd
  change g (D z) = F.indicator u (D z) at hInd
  rw [hg',hInd]
  by_cases hz : D z ∈ F
  · rw [indicator_of_mem hz,indicator_of_mem (show z ∈ D ⁻¹' F from hz),hu]
  · rw [indicator_of_not_mem hz,indicator_of_not_mem (show z ∉ D ⁻¹' F from hz),mul_zero]

theorem rareCentered_rescaling_tail_le (L : ℝ) [Fact (0 < L)]
    (a : ℝ) (u : UnitTorusL2) (M : ℝ) :
    let b := centeredTorusL2Embedding L ((Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L)))
      (((a : ℂ) • rareTorusRescaling L u) : PhysicalTorusL2 L))
    let F := (Metric.closedBall (0 : UnitTorus) (L⁻¹*M))ᶜ
    let hF : MeasurableSet F := Metric.isClosed_closedBall.measurableSet.compl
    (∫ x in (Metric.closedBall 0 M)ᶜ, (b x)^2) ≤ a^2 * ‖restrictedTorusL2 F hF u‖^2 := by
  intro b F hF
  let D := rareTorusDilation L
  let C := centeredFundamentalCell4 L
  let G := (Metric.closedBall (0 : Coordinates 4) M)ᶜ
  let hG : MeasurableSet G := Metric.isClosed_closedBall.measurableSet.compl
  let v : PhysicalTorusL2 L := (a : ℂ) • rareTorusRescaling L u
  let w : PhysicalTorusL2 L := (a : ℂ) • rareTorusRescaling L (restrictedTorusL2 F hF u)
  let Rp := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))
  let b₀ := centeredTorusL2Embedding L (Rp w)
  have hW : ⇑w =ᵐ[(volume : Measure (PAMTorus L))] (D ⁻¹' F).indicator v := by
    filter_upwards [Lp.coeFn_smul (a : ℂ) (rareTorusRescaling L u),
      Lp.coeFn_smul (a : ℂ) (rareTorusRescaling L (restrictedTorusL2 F hF u)),
      rareTorusRescaling_restrict_coe L u hF] with z hv hw hR
    change v z = ((a : ℂ) • ⇑(rareTorusRescaling L u)) z at hv
    change w z = ((a : ℂ) • ⇑(rareTorusRescaling L (restrictedTorusL2 F hF u))) z at hw
    rw [hw,Pi.smul_apply,hR]
    by_cases hz : z ∈ D ⁻¹' F
    · rw [indicator_of_mem hz,indicator_of_mem hz,hv,Pi.smul_apply]
    · rw [indicator_of_not_mem hz,indicator_of_not_mem hz,smul_zero]
  have hP := torusProjection4_centered_measurePreserving L
  have hInd : ⇑b₀ =ᵐ[(volume : Measure (Coordinates 4))] G.indicator b := by
    apply (centeredTorusL2Embedding_coe L (Rp w)).trans
    have hC : MeasurableSet C := centeredFundamentalCell4_measurable L
    have hCut : ∀ᵐ x ∂(volume.restrict C : Measure (Coordinates 4)),
        (Rp w) (torusProjection4 L x) = G.indicator (fun y => (Rp v) (torusProjection4 L y)) x := by
      filter_upwards [hP.quasiMeasurePreserving.ae hW,
        hP.quasiMeasurePreserving.ae (Complex.reCLM.coeFn_compLpL w),
        hP.quasiMeasurePreserving.ae (Complex.reCLM.coeFn_compLpL v),
        ae_restrict_mem hC] with x hw hrw hrv hx
      change (Rp w) (torusProjection4 L x) = (w (torusProjection4 L x)).re at hrw
      change (Rp v) (torusProjection4 L x) = (v (torusProjection4 L x)).re at hrv
      have hF' : torusProjection4 L x ∈ D ⁻¹' F ↔ x ∈ G := by
        change ¬ D (torusProjection4 L x) ∈ Metric.closedBall 0 (L⁻¹*M) ↔
          ¬ x ∈ Metric.closedBall 0 M
        rw [rareTorusDilation_closedBall_origin_iff,rareCenteredRepresentative_projection L hx,
          Metric.mem_closedBall,dist_zero_right]
      rw [hrw,hw]
      by_cases hg : x ∈ G
      · rw [indicator_of_mem hg,indicator_of_mem (hF'.2 hg),hrv]
      · rw [indicator_of_not_mem hg,indicator_of_not_mem (mt hF'.1 hg),Complex.zero_re]
    have hExt := (ae_eq_restrict_iff_indicator_ae_eq hC).mp hCut
    refine hExt.trans ?_
    filter_upwards [centeredTorusL2Embedding_coe L (Rp v)] with x hb
    change b x = C.indicator ((Rp v) ∘ torusProjection4 L) x at hb
    by_cases hg : x ∈ G
    · rw [indicator_of_mem hg,hb]
      by_cases hx : x ∈ C <;> simp [hx,hg,Function.comp_def]
    · rw [indicator_of_not_mem hg]
      by_cases hx : x ∈ C <;> simp [hx,hg]
  have hSquare : (∫ x in G, (b x)^2) = ‖b₀‖^2 := by
    rw [← integral_indicator hG,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hInd] with x hx
    rw [hx]
    by_cases hg : x ∈ G <;> simp [hg,pow_two, real_inner_comm]
  have hNorm : ‖b₀‖ ≤ |a| * ‖restrictedTorusL2 F hF u‖ := by
    rw [show ‖b₀‖ = ‖Rp w‖ from (centeredTorusL2Embedding L).norm_map _]
    have hR : ‖Complex.reCLM‖ ≤ 1 :=
      Complex.reCLM.opNorm_le_bound zero_le_one fun z => by
        simpa only [one_mul,Real.norm_eq_abs] using Complex.abs_re_le_norm z
    have hRp : ‖Rp‖ ≤ 1 := (Complex.reCLM.norm_compLpL_le (p := 2)
      (μ := (volume : Measure (PAMTorus L)))).trans hR
    calc
      _ ≤ ‖Rp‖*‖w‖ := Rp.le_opNorm _
      _ ≤ 1*‖w‖ := mul_le_mul_of_nonneg_right hRp (norm_nonneg _)
      _ = |a| * ‖restrictedTorusL2 F hF u‖ := by
        rw [one_mul,show ‖w‖ = _ from norm_smul _ _,Complex.norm_real,Real.norm_eq_abs,
          LinearIsometryEquiv.norm_map]
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rw [mul_pow,sq_abs] at hSq
  exact hSquare.le.trans hSq

end FixedMass
