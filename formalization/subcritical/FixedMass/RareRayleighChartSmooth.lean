import FixedMass.RareRayleighChartPotential
import FixedMass.RareCenteredSmoothTest
import FixedMass.RareHeatTail

/-! Zero extension of the dilated smooth Rayleigh test from the
centered torus chart to the common Euclidean space. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareClosedBall_subset_centeredOpenCell {r L : ℝ} (h : r < L/2) :
    Metric.closedBall (0 : Coordinates 4) r ⊆ rareCenteredOpenCell L := by
  intro x hx j _
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  have hj : |x j| ≤ r := (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j :
    |x j| ≤ ‖x‖).trans hx
  exact ⟨by linarith only [h,neg_abs_le (x j),hj],by linarith only [h,le_abs_self (x j),hj]⟩

theorem rareProjection_image_closedBall {L r : ℝ} [Fact (0 < L)] (hr : r < L/2) :
    torusProjection4 L '' Metric.closedBall (0 : Coordinates 4) r =
      Metric.closedBall (0 : PAMTorus L) r := by
  have hL : 0 < L := Fact.out
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall,rareCenteredProjection_dist_zero L
      (rareCenteredOpenCell_subset L (rareClosedBall_subset_centeredOpenCell hr hx))]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  · intro z hz
    let x := rareCenteredRepresentative L z
    have hx : x ∈ centeredFundamentalCell4 L := by
      intro i _
      change x i ∈ Ico (-L/2) (L/2)
      rw [show L/2 = -L/2+L by ring]
      exact ((AddCircle.measurableEquivIco L (-L/2)) (z i)).2
    have hP : torusProjection4 L x = z := torusProjection4_rareCenteredRepresentative L z
    refine ⟨x,?_ ,hP⟩
    rw [Metric.mem_closedBall,dist_zero_right,← rareCenteredProjection_dist_zero L hx,hP]
    exact hz

private theorem inv_smul_mem_centeredCell {L : ℝ} (hL : 0 < L) {x : Coordinates 4}
    (hx : x ∈ centeredFundamentalCell4 L) : L⁻¹ • x ∈ centeredFundamentalCell4 1 := by
  intro i hi
  have h := hx i hi
  change -L/2 ≤ x i ∧ x i < L/2 at h
  change -(1 : ℝ)/2 ≤ L⁻¹ * x i ∧ L⁻¹ * x i < 1/2
  rw [mul_comm L⁻¹,← div_eq_mul_inv,le_div_iff₀ hL,div_lt_iff₀ hL]
  constructor <;> linarith only [h.1,h.2]

def rareRayleighSmoothDilation (L : ℝ) (F : C(UnitTorus, ℂ)) (x : Coordinates 4) : ℝ :=
  L⁻¹ ^ (2 : ℕ) * (F (torusProjection4 1 (L⁻¹ • x))).re

def rareRayleighSmoothLift (L : ℝ) (F : C(UnitTorus, ℂ)) : Coordinates 4 → ℝ :=
  (centeredFundamentalCell4 L).indicator (rareRayleighSmoothDilation L F)

theorem rareRayleighSmoothLift_support {L r : ℝ} (hL : 0 < L) (hr : r < 1/2)
    {F : C(UnitTorus, ℂ)} (hF : tsupport (F : UnitTorus → ℂ) ⊆ torusProjection4 1 '' Metric.closedBall 0 r) :
    tsupport (rareRayleighSmoothLift L F) ⊆ Metric.closedBall 0 (L*r) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hx₀ : x ∈ centeredFundamentalCell4 L := by
    by_contra hn
    exact hx (indicator_of_not_mem hn _)
  have hx₁ : F (torusProjection4 1 (L⁻¹ • x)) ≠ 0 := by
    intro hz
    apply hx
    simp only [rareRayleighSmoothLift,indicator_of_mem hx₀,rareRayleighSmoothDilation,hz,Complex.zero_re,mul_zero]
  obtain ⟨y,hy,hxy⟩ := hF (subset_tsupport _ hx₁)
  have hy₀ : y ∈ centeredFundamentalCell4 1 := rareCenteredOpenCell_subset 1
    (rareClosedBall_subset_centeredOpenCell hr hy)
  have hxy' := congrArg (rareCenteredRepresentative 1) hxy
  rw [rareCenteredRepresentative_projection 1 hy₀,
    rareCenteredRepresentative_projection 1 (inv_smul_mem_centeredCell hL hx₀)] at hxy'
  rw [Metric.mem_closedBall,dist_zero_right,hxy',norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hy
  rw [Metric.mem_closedBall,dist_zero_right]
  have h := mul_le_mul_of_nonneg_left hy hL.le
  rw [← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul] at h
  exact h

theorem rareRayleighSmoothLift_compactSupport {L r : ℝ} (hL : 0 < L) (hr : r < 1/2)
    {F : C(UnitTorus, ℂ)} (hF : tsupport (F : UnitTorus → ℂ) ⊆ torusProjection4 1 '' Metric.closedBall 0 r) :
    HasCompactSupport (rareRayleighSmoothLift L F) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (rareRayleighSmoothLift_support hL hr hF)

theorem rareRayleighSmoothLift_contDiff {L r : ℝ} (hL : 0 < L) (hr : r < 1/2)
    {F : C(UnitTorus, ℂ)}
    (hSmooth : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x)))
    (hF : tsupport (F : UnitTorus → ℂ) ⊆ torusProjection4 1 '' Metric.closedBall 0 r) :
    ContDiff ℝ ∞ (rareRayleighSmoothLift L F) := by
  let g := rareRayleighSmoothDilation L F
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp (hSmooth.comp (contDiff_const.smul contDiff_id)))
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ rareCenteredOpenCell L
  · refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_rareCenteredOpenCell L).mem_nhds hx] with y hy
    exact indicator_of_mem (rareCenteredOpenCell_subset L hy) g
  · have hSupport := rareRayleighSmoothLift_support hL hr hF
    have hNon : x ∉ tsupport (rareRayleighSmoothLift L F) := fun h =>
      hx (rareClosedBall_subset_centeredOpenCell (show L*r < L/2 by nlinarith only [hL,hr]) (hSupport h))
    have hEq : rareRayleighSmoothLift L F =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hNon] with y hy
      by_contra hn
      exact hy (subset_tsupport _ hn)
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq hEq

end FixedMass
