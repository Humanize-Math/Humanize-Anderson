import FixedMass.RareDistanceLevel
import Mathlib.Topology.Sets.Compacts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Hausdorff convergence of active centers gives the local (L^2)
and bounded weak-* convergence of the actual added screening potential. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped ENNReal Pointwise Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

def rareAddedRegion (A : Set (Coordinates 4)) (r : ℝ) : Set (Coordinates 4) :=
  {x | A.Nonempty ∧ infDist x A ≤ r}

theorem rareAddedRegion_of_nonempty {A : Set (Coordinates 4)} (hA : A.Nonempty) (r : ℝ) :
    rareAddedRegion A r = {x | infDist x A ≤ r} := by
  ext x
  simp [rareAddedRegion,hA]

@[simp] theorem rareAddedRegion_empty (r : ℝ) :
    rareAddedRegion (∅ : Set (Coordinates 4)) r = ∅ := by
  ext x
  simp [rareAddedRegion]

theorem rareAddedRegion_measurable (A : Set (Coordinates 4)) (r : ℝ) :
    MeasurableSet (rareAddedRegion A r) := by
  by_cases h : A.Nonempty
  · rw [rareAddedRegion_of_nonempty h]
    exact (continuous_infDist_pt A).measurable measurableSet_Iic
  · have hEmpty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [hEmpty,rareAddedRegion_empty]
    exact MeasurableSet.empty

theorem rareAddedRegion_eq_iUnion_closedBall {A : Set (Coordinates 4)} (hA : IsClosed A) (hNE : A.Nonempty)
    (r : ℝ) : rareAddedRegion A r = ⋃ a ∈ A, closedBall a r := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hy'⟩ := hA.exists_infDist_eq_dist hNE x
    exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hy,mem_closedBall.mpr (hy' ▸ hx.2)⟩⟩
  · rintro hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp hx
    obtain ⟨hyA,hyR⟩ := mem_iUnion.mp hy
    exact ⟨hNE,(infDist_le_dist_of_mem hyA).trans (mem_closedBall.mp hyR)⟩

def rareAddedPotential (A : Set (Coordinates 4)) (η B : ℝ) : Coordinates 4 → ℝ :=
  (rareAddedRegion A (2*B*η)).indicator (fun _ => 2 * η⁻¹ ^ (2 : ℕ))

@[simp] theorem rareAddedPotential_empty (η B : ℝ) :
    rareAddedPotential (∅ : Set (Coordinates 4)) η B = 0 := by
  ext x
  simp [rareAddedPotential]

theorem rareAddedPotential_measurable (A : Set (Coordinates 4)) (η B : ℝ) :
    Measurable (rareAddedPotential A η B) :=
  measurable_const.indicator (rareAddedRegion_measurable _ _)

theorem rareAddedPotential_nonneg (A : Set (Coordinates 4)) (η B : ℝ) (x : Coordinates 4) :
    0 ≤ rareAddedPotential A η B x := by
  unfold rareAddedPotential
  by_cases hx : x ∈ rareAddedRegion A (2*B*η)
  · rw [indicator_of_mem hx]
    positivity
  · rw [indicator_of_not_mem hx]

theorem rareAddedPotential_le (A : Set (Coordinates 4)) (η B : ℝ) (x : Coordinates 4) :
    rareAddedPotential A η B x ≤ 2 * η⁻¹ ^ (2 : ℕ) := by
  unfold rareAddedPotential
  by_cases hx : x ∈ rareAddedRegion A (2*B*η)
  · rw [indicator_of_mem hx]
  · rw [indicator_of_not_mem hx]
    positivity

theorem eventually_rareAddedRegion_same_away_from_level
    (A : ℕ → NonemptyCompacts (Coordinates 4)) (A₀ : NonemptyCompacts (Coordinates 4))
    (hA : Tendsto (fun n => hausdorffDist (A n : Set (Coordinates 4)) A₀) atTop (𝓝 0))
    (r : ℕ → ℝ) {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x : Coordinates 4, δ ≤ |infDist x (A₀ : Set (Coordinates 4))-r₀| →
      (x ∈ rareAddedRegion (A n : Set (Coordinates 4)) (r n) ↔
        x ∈ rareAddedRegion (A₀ : Set (Coordinates 4)) r₀) := by
  filter_upwards [(Metric.tendsto_nhds.mp hA) (δ/2) (half_pos hδ),
    (Metric.tendsto_nhds.mp hr) (δ/2) (half_pos hδ)] with n hn hn' x hx
  have hFin : EMetric.hausdorffEdist (A n : Set (Coordinates 4)) A₀ ≠ ⊤ :=
    hausdorffEdist_ne_top_of_nonempty_of_bounded (A n).nonempty A₀.nonempty
      (A n).isCompact.isBounded A₀.isCompact.isBounded
  have hFin' : EMetric.hausdorffEdist (A₀ : Set (Coordinates 4)) (A n) ≠ ⊤ := by
    rw [EMetric.hausdorffEdist_comm]
    exact hFin
  have h₁ := infDist_le_infDist_add_hausdorffDist (x := x) hFin
  have h₂ := infDist_le_infDist_add_hausdorffDist (x := x) hFin'
  rw [hausdorffDist_comm] at h₂
  have hDist : |infDist x (A n : Set (Coordinates 4)) - infDist x (A₀ : Set (Coordinates 4))| ≤
      hausdorffDist (A n : Set (Coordinates 4)) A₀ := abs_le.mpr
    ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hn₂ : hausdorffDist (A n : Set (Coordinates 4)) A₀ < δ/2 := by
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg] using hn
  rw [Real.dist_eq] at hn'
  have hDifference : |(infDist x (A n : Set (Coordinates 4))-r n) -
      (infDist x (A₀ : Set (Coordinates 4))-r₀)| < δ := by
    rw [show (infDist x (A n : Set (Coordinates 4))-r n) -
      (infDist x (A₀ : Set (Coordinates 4))-r₀) =
        (infDist x (A n : Set (Coordinates 4))-infDist x (A₀ : Set (Coordinates 4)))-(r n-r₀) by ring]
    exact (abs_sub _ _).trans_lt (by linarith only [hDist,hn₂,hn'])
  rw [abs_lt] at hDifference
  rw [rareAddedRegion_of_nonempty (A n).nonempty,rareAddedRegion_of_nonempty A₀.nonempty]
  change infDist x (A n : Set (Coordinates 4)) ≤ r n ↔ infDist x (A₀ : Set (Coordinates 4)) ≤ r₀
  by_cases h : infDist x (A₀ : Set (Coordinates 4)) ≤ r₀
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hx
    exact iff_of_true (by linarith only [hx,hDifference.2]) h
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))] at hx
    exact iff_of_false (by linarith only [hx,hDifference.1]) h

theorem ae_tendsto_rareAddedPotential
    (A : ℕ → NonemptyCompacts (Coordinates 4)) (A₀ : NonemptyCompacts (Coordinates 4))
    (hA : Tendsto (fun n => hausdorffDist (A n : Set (Coordinates 4)) A₀) atTop (𝓝 0))
    (η : ℕ → ℝ) {η₀ B : ℝ} (hη₀ : 0 < η₀) (hB : 0 < B)
    (hη : Tendsto η atTop (𝓝 η₀)) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      Tendsto (fun n => rareAddedPotential (A n : Set (Coordinates 4)) (η n) B x) atTop
        (𝓝 (rareAddedPotential (A₀ : Set (Coordinates 4)) η₀ B x)) := by
  let r (n : ℕ) := 2*B*η n
  let r₀ := 2*B*η₀
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr : Tendsto r atTop (𝓝 r₀) := hη.const_mul (2*B)
  have hNull := rare_measure_infDist_level_zero (A₀ : Set (Coordinates 4)) A₀.isCompact.isClosed hr₀
  have hAE : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), infDist x (A₀ : Set (Coordinates 4)) ≠ r₀ := by
    exact ae_iff.2 (by simpa only [not_not] using hNull)
  have hAmp : Tendsto (fun n => 2 * (η n)⁻¹ ^ (2 : ℕ)) atTop (𝓝 (2*η₀⁻¹ ^ (2 : ℕ))) :=
    ((hη.inv₀ hη₀.ne').pow 2).const_mul 2
  filter_upwards [hAE] with x hx
  have hδ : 0 < |infDist x (A₀ : Set (Coordinates 4))-r₀| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hSet := (eventually_rareAddedRegion_same_away_from_level A A₀ hA r hr hδ).mono
    (fun n hn => hn x le_rfl)
  by_cases hx₀ : x ∈ rareAddedRegion (A₀ : Set (Coordinates 4)) r₀
  · change Tendsto _ atTop (𝓝 ((rareAddedRegion (A₀ : Set (Coordinates 4)) r₀).indicator
      (fun _ => 2*η₀⁻¹ ^ (2 : ℕ)) x))
    rw [indicator_of_mem hx₀]
    refine hAmp.congr' (hSet.mono fun n hn => ?_)
    change (2 : ℝ)*(η n)⁻¹ ^ (2 : ℕ) = rareAddedPotential (A n : Set (Coordinates 4)) (η n) B x
    rw [rareAddedPotential,indicator_of_mem (hn.mpr hx₀)]
  · change Tendsto _ atTop (𝓝 ((rareAddedRegion (A₀ : Set (Coordinates 4)) r₀).indicator
      (fun _ => 2*η₀⁻¹ ^ (2 : ℕ)) x))
    rw [indicator_of_not_mem hx₀]
    refine (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
      (hSet.mono fun n hn => ?_)
    exact (indicator_of_not_mem (fun hy => hx₀ (hn.mp hy)) _).symm

private theorem eventually_rareAddedPotential_bound
    (A : ℕ → NonemptyCompacts (Coordinates 4)) (A₀ : NonemptyCompacts (Coordinates 4))
    (η : ℕ → ℝ) {η₀ B : ℝ} (hη₀ : 0 < η₀) (hη : Tendsto η atTop (𝓝 η₀)) :
    ∀ᶠ n in atTop, ∀ x : Coordinates 4,
      ‖rareAddedPotential (A n : Set (Coordinates 4)) (η n) B x -
        rareAddedPotential (A₀ : Set (Coordinates 4)) η₀ B x‖ ≤ 4*(η₀/2)⁻¹ ^ (2 : ℕ) := by
  filter_upwards [(Metric.tendsto_nhds.mp hη) (η₀/2) (half_pos hη₀)] with n hn x
  rw [Real.dist_eq,abs_lt] at hn
  have hMin : η₀/2 ≤ η n := by linarith only [hn.1]
  have hMin' : η₀/2 ≤ η₀ := by linarith only [hη₀]
  have hLe {a : ℝ} (ha : η₀/2 ≤ a) : 2*a⁻¹ ^ (2 : ℕ) ≤ 2*(η₀/2)⁻¹ ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr ((half_pos hη₀).le.trans ha))
      (inv_anti₀ (half_pos hη₀) ha) 2) (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (rareAddedPotential_nonneg _ _ _ _),Real.norm_of_nonneg (rareAddedPotential_nonneg _ _ _ _)]
  exact (add_le_add ((rareAddedPotential_le _ _ _ _).trans (hLe hMin))
    ((rareAddedPotential_le _ _ _ _).trans (hLe hMin'))).trans_eq (by ring)

theorem tendsto_rareAddedPotential_localL2
    (A : ℕ → NonemptyCompacts (Coordinates 4)) (A₀ : NonemptyCompacts (Coordinates 4))
    (hA : Tendsto (fun n => hausdorffDist (A n : Set (Coordinates 4)) A₀) atTop (𝓝 0))
    (η : ℕ → ℝ) {η₀ B : ℝ} (hη₀ : 0 < η₀) (hB : 0 < B)
    (hη : Tendsto η atTop (𝓝 η₀)) (E : Set (Coordinates 4)) (hE : IsCompact E) :
    Tendsto (fun n => ∫ x in E, ‖rareAddedPotential (A n : Set (Coordinates 4)) (η n) B x -
      rareAddedPotential (A₀ : Set (Coordinates 4)) η₀ B x‖ ^ (2 : ℕ)) atTop (𝓝 0) := by
  let ν : Measure (Coordinates 4) := volume.restrict E
  letI : IsFiniteMeasure ν := ⟨by
    change (volume.restrict E) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hE.measure_lt_top⟩
  let f (n : ℕ) (x : Coordinates 4) := ‖rareAddedPotential (A n : Set (Coordinates 4)) (η n) B x -
    rareAddedPotential (A₀ : Set (Coordinates 4)) η₀ B x‖ ^ (2 : ℕ)
  have hF (n : ℕ) : AEStronglyMeasurable (f n) ν :=
    ((((rareAddedPotential_measurable _ _ _).sub (rareAddedPotential_measurable _ _ _)).norm).pow_const 2).aestronglyMeasurable
  let M := 4*(η₀/2)⁻¹ ^ (2 : ℕ)
  have hBound : ∀ᶠ n in atTop, ∀ᵐ x ∂ν, ‖f n x‖ ≤ M^2 := by
    filter_upwards [eventually_rareAddedPotential_bound (B := B) A A₀ η hη₀ hη] with n hn
    exact .of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hn x) 2
  have hPt : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (ae_tendsto_rareAddedPotential A A₀ hA η hη₀ hB hη)] with x hx
    have hc : Tendsto (fun _ : ℕ => rareAddedPotential (A₀ : Set (Coordinates 4)) η₀ B x) atTop
      (𝓝 (rareAddedPotential (A₀ : Set (Coordinates 4)) η₀ B x)) := tendsto_const_nhds
    simpa only [f,sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using (hx.sub hc).norm.pow 2
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun _ : Coordinates 4 => M^2) (.of_forall hF) hBound (integrable_const _) hPt

theorem tendsto_rareAddedPotential_integral_mul
    (A : ℕ → NonemptyCompacts (Coordinates 4)) (A₀ : NonemptyCompacts (Coordinates 4))
    (hA : Tendsto (fun n => hausdorffDist (A n : Set (Coordinates 4)) A₀) atTop (𝓝 0))
    (η : ℕ → ℝ) {η₀ B : ℝ} (hη₀ : 0 < η₀) (hB : 0 < B)
    (hη : Tendsto η atTop (𝓝 η₀)) (f : Coordinates 4 → ℝ) (hf : Integrable f) :
    Tendsto (fun n => ∫ x, rareAddedPotential (A n : Set (Coordinates 4)) (η n) B x * f x) atTop
      (𝓝 (∫ x, rareAddedPotential (A₀ : Set (Coordinates 4)) η₀ B x * f x)) := by
  let a (n : ℕ) := rareAddedPotential (A n : Set (Coordinates 4)) (η n) B
  let b := rareAddedPotential (A₀ : Set (Coordinates 4)) η₀ B
  let M := 4*(η₀/2)⁻¹ ^ (2 : ℕ) + 2*η₀⁻¹ ^ (2 : ℕ)
  have hF (n : ℕ) : AEStronglyMeasurable (fun x => a n x * f x) (volume : Measure (Coordinates 4)) :=
    (rareAddedPotential_measurable _ _ _).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hBound : ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a n x * f x‖ ≤ M*‖f x‖ := by
    filter_upwards [eventually_rareAddedPotential_bound (B := B) A A₀ η hη₀ hη] with n hn
    refine .of_forall fun x => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖a n x‖ = ‖(a n x-b x)+b x‖ := by rw [sub_add_cancel]
      _ ≤ ‖a n x-b x‖+‖b x‖ := norm_add_le _ _
      _ ≤ M := add_le_add (hn x) ((Real.norm_of_nonneg (rareAddedPotential_nonneg _ _ _ _)).trans_le
        (rareAddedPotential_le _ _ _ _))
  have hPt : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => a n x * f x) atTop (𝓝 (b x*f x)) :=
    (ae_tendsto_rareAddedPotential A A₀ hA η hη₀ hB hη).mono fun x hx => hx.mul_const (f x)
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x => M*‖f x‖) (.of_forall hF) hBound (hf.norm.const_mul M) hPt

end FixedMass
