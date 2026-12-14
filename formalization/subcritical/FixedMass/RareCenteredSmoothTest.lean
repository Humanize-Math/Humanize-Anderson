import FixedMass.RareWeakLimitTesting
import PAM4D.ComplexHeatContinuous
import PAM4D.PhysicalDiagram

/-! Compactly supported smooth tests on the expanding centered chart. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

def rareCenteredOpenCell (L : ℝ) : Set (Coordinates 4) :=
  Set.pi Set.univ (fun _ => Ioo (-L / 2) (L / 2))

theorem isOpen_rareCenteredOpenCell (L : ℝ) : IsOpen (rareCenteredOpenCell L) :=
  isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

theorem rareCenteredOpenCell_subset (L : ℝ) :
    rareCenteredOpenCell L ⊆ centeredFundamentalCell4 L := by
  intro x hx i hi
  exact ⟨(hx i hi).1.le,(hx i hi).2⟩

theorem torusProjection4_rareCenteredRepresentative (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    torusProjection4 L (rareCenteredRepresentative L x) = x := by
  funext i
  exact (AddCircle.measurableEquivIco L (-L / 2)).symm_apply_apply (x i)

section Periodization

variable {E : Type*} [NormedAddCommGroup E]

/-- In a neighborhood lifting a point of the support, the centered
periodization is exactly a translate of the original function. -/
theorem rareCenteredLift_eq_near_support (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → E} (hSupp : tsupport f ⊆ rareCenteredOpenCell L)
    {x y : Coordinates 4} (hy : y ∈ tsupport f) (hxy : torusProjection4 L x = torusProjection4 L y) :
    ∃ ℓ : Coordinates 4, x - ℓ = y ∧
      (fun z => f (rareCenteredRepresentative L (torusProjection4 L z))) =ᶠ[𝓝 x]
        fun z => f (z - ℓ) := by
  obtain ⟨k,hk⟩ := torusProjection4_eq_lift L hxy
  let ℓ := gridPoint L k
  have hxy' : x - ℓ = y := by rw [hk]; exact add_sub_cancel_right y ℓ
  have hNear : ∀ᶠ z : Coordinates 4 in 𝓝 x, z - ℓ ∈ rareCenteredOpenCell L :=
    ((continuous_id.sub continuous_const).continuousAt.tendsto)
      ((isOpen_rareCenteredOpenCell L).mem_nhds (hxy' ▸ hSupp hy))
  refine ⟨ℓ,hxy',?_⟩
  filter_upwards [hNear] with z hz
  have hπ : torusProjection4 L (z - ℓ) = torusProjection4 L z := by
    have h := torusProjection4_add_grid L (z - ℓ) k
    change torusProjection4 L (z - ℓ + ℓ) = torusProjection4 L (z - ℓ) at h
    rw [sub_add_cancel] at h
    exact h.symm
  rw [← hπ,rareCenteredRepresentative_projection L (rareCenteredOpenCell_subset L hz)]

/-- The periodization vanishes near each point whose projection avoids
the compact support image. -/
theorem rareCenteredLift_eq_zero_off_support (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → E} (hF : HasCompactSupport f)
    {x : Coordinates 4} (hx : torusProjection4 L x ∉ torusProjection4 L '' tsupport f) :
    (fun z => f (rareCenteredRepresentative L (torusProjection4 L z))) =ᶠ[𝓝 x] fun _ => 0 := by
  let K := torusProjection4 L '' tsupport f
  have hπ := (complexHeatProjection_quotient L).continuous
  have hK : IsClosed K := (hF.image hπ).isClosed
  have hAvoid : ∀ᶠ z : Coordinates 4 in 𝓝 x, torusProjection4 L z ∈ Kᶜ :=
    hπ.continuousAt.tendsto (hK.isOpen_compl.mem_nhds hx)
  filter_upwards [hAvoid] with z hz
  by_contra hz'
  apply hz
  exact ⟨rareCenteredRepresentative L (torusProjection4 L z),subset_tsupport _ hz',
    torusProjection4_rareCenteredRepresentative L _⟩

variable [NormedSpace ℝ E]

theorem contDiff_rareCenteredLift (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → E} (hSmooth : ContDiff ℝ ∞ f) (hF : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) :
    ContDiff ℝ ∞ (fun z => f (rareCenteredRepresentative L (torusProjection4 L z))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : torusProjection4 L x ∈ torusProjection4 L '' tsupport f
  · obtain ⟨y,hy,hxy⟩ := hx
    obtain ⟨ℓ,_,hEq⟩ := rareCenteredLift_eq_near_support L hSupp hy hxy.symm
    exact (hSmooth.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hEq
  · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (rareCenteredLift_eq_zero_off_support L hF hx)

def rareCenteredSmoothPeriodization (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → E} (hSmooth : ContDiff ℝ ∞ f) (hF : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) : C(PAMTorus L,E) :=
  ⟨f ∘ rareCenteredRepresentative L,(complexHeatProjection_quotient L).continuous_iff.2
    (contDiff_rareCenteredLift L hSmooth hF hSupp).continuous⟩

theorem rareCenteredSmoothPeriodization_contDiff (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → E} (hSmooth : ContDiff ℝ ∞ f) (hF : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) :
    ContDiff ℝ ∞ (fun z => rareCenteredSmoothPeriodization L hSmooth hF hSupp (torusProjection4 L z)) :=
  contDiff_rareCenteredLift L hSmooth hF hSupp

theorem rareCenteredSmoothPeriodization_projection (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → E} (hSmooth : ContDiff ℝ ∞ f) (hF : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) {x : Coordinates 4}
    (hx : x ∈ centeredFundamentalCell4 L) :
    rareCenteredSmoothPeriodization L hSmooth hF hSupp (torusProjection4 L x) = f x := by
  change f (rareCenteredRepresentative L (torusProjection4 L x)) = f x
  rw [rareCenteredRepresentative_projection L hx]

end Periodization

/-- For a fixed smooth test, large enough centered charts contain its
whole support, including the region on which its derivatives live. -/
theorem eventually_support_subset_rareCenteredOpenCell
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (k : RareWeakPDETest) :
    ∀ᶠ n in atTop, tsupport k.value ⊆ rareCenteredOpenCell (L n) :=
  have ⟨D,hD⟩ := k.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  ((tendsto_atTop.1 hL) (2 * D + 1)).mono fun n hn x hx i _ => by
    have hx₀ : ‖x‖ ≤ D := hD x hx
    have hi : |x i| ≤ D :=
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hx₀
    exact ⟨by linarith only [hn,neg_abs_le (x i),hi],by linarith only [hn,le_abs_self (x i),hi]⟩

end FixedMass
