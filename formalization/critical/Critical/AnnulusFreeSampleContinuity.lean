import Critical.AnnulusFreePacket
import Critical.AnnulusFreeQuadMeasure

noncomputable section
namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D Filter Topology Set
open scoped ENNReal FixedMass
local instance whirlPacketContinuityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPacketContinuityVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Ω : Type*} {l : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "π₀" => Measure.prod (σ) (σ)


variable {r : Regions UnitTorus μ} {H₀ s : Set Ω} {v : View n N θ}
    {w W c : ℝ} {F U : Ω → K} {Y : Ω → Directions l}
local notation "Q" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (Q)


private theorem projected_norm_cont {E : Type} [NormedAddCommGroup E] (L : (S) → E)
    (hc : Continuous L) : Continuous (fun u => ‖L u‖) := hc.norm

namespace View

private def contactCLM (v : View n N θ) (x : UnitTorus) (i : Cell n)
    (u : S) : K →L[ℂ] ℂ :=
  let H := physicalHeatVector (L:=1) (show 0 < v.old/16 by linarith only [v.active])
  (innerSL ℂ (H (baseAt x i u).1)).comp
    (ContinuousLinearMap.apply ℂ UnitTorusL2 (H (baseAt x i u).2))

omit [NeZero n] in
private theorem contact_cont (v : View n N θ) (x : UnitTorus) (i : Cell n) :
    Continuous (v.contactCLM x i) := by
  let ht : 0 < v.old/16 := by linarith only [v.active]
  have h := continuous_physicalHeatVector (L:=1) ht
  have he : Continuous (baseAt x i) := continuous_id.add continuous_const
  exact ((innerSL ℂ).continuous.comp (h.comp he.fst)).clm_comp
    ((ContinuousLinearMap.apply ℂ UnitTorusL2 : UnitTorusL2 →L[ℂ] (K →L[ℂ] UnitTorusL2)).continuous.comp
      (h.comp he.snd))

private theorem entry_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ν : Measure Ω} {F : Ω → E} (hF : eLpNorm F 128 ν < ∞)
    (L : (S) → E →L[ℂ] ℂ) (hL : Continuous L) (y : S) (a b : ℝ)
    (hM : Measurable (fun z : (S) × Ω => b*(L z.1 (F z.2)).re))
    (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 y, Bill ν (fun z => a*(b*(L u (F z)).re) - a*(b*(L y (F z)).re)) ε := by
  let c (u : S) := |a*b| * ‖L u-L y‖
  let K₀ := (eLpNorm F 128 ν).toReal
  have hd : Continuous (fun u => L u - L y) := hL.sub continuous_const
  have hn := projected_norm_cont (E:=(E →L[ℂ] ℂ)) (fun u => L u - L y) hd
  have hc : Continuous c := continuous_const.mul hn
  have he : c y*K₀ < ε := by simpa [c] using hε
  filter_upwards [((hc.mul continuous_const).continuousAt.eventually (gt_mem_nhds he))] with u hu
  have hm (r : S) : Measurable (fun z => a*(b*(L r (F z)).re)) :=
    measurable_const.mul (hM.comp (measurable_const.prodMk measurable_id))
  refine ⟨hε.le,(hm u).sub (hm y),?_⟩
  have hb : ∀ᵐ z ∂ν, ‖a*(b*(L u (F z)).re) - a*(b*(L y (F z)).re)‖ ≤
      c u * ‖F z‖ := by
    refine .of_forall fun z => ?_
    rw [← mul_sub,← mul_sub,← mul_assoc,Real.norm_eq_abs,abs_mul,← Complex.sub_re]
    unfold c
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((L u - L y).le_opNorm (F z))) (abs_nonneg _)
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb 128).trans
  have hc' : 0 ≤ c u := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hu' := ENNReal.ofReal_le_ofReal (show c u*K₀ ≤ ε from hu.le)
  unfold K₀ at hu'
  rw [ENNReal.ofReal_mul hc', ENNReal.ofReal_toReal hF.ne] at hu'
  exact hu'

omit [NeZero n] in
/-- Moving a pair of heat tests is continuous in every finite moment
in which the operator norm itself is finite. -/
theorem localValue_small (v : View n N θ) {ν : Measure Ω}
    (hF : eLpNorm F 128 ν < ∞) (x : UnitTorus) (i : Cell n) (y : S) (a : ℝ)
    (hM : Measurable (fun z : (S) × Ω => v.localValue x (F z.2) i z.1))
    (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 y, Bill ν (fun z => a*v.localValue x (F z) i u -
      a*v.localValue x (F z) i y) ε :=
  entry_change (E:=K) hF (v.contactCLM x i) (v.contact_cont x i) y a
    (((1/(n:ℝ))^2)⁻¹) hM hε

end View
end Critical.Tangent.FreeSum
