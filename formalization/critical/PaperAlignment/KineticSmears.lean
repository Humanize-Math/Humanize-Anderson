import PaperAlignment.KineticHeatProbe
import Critical.AlarmMaskPair

/-! Pointwise bounds for the compensated heat against Morrey data. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance heatSmearUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100




variable {B : KineticMatrix} (hB : B.det ≠ 0)
variable {k : RareWeakPDETest} {h : EuclideanRealL2} {w : ℕ → EuclideanRealL2}
    {η : ℕ → ℝ} {α Q q : ℝ} (b : Smears k h w η α)
    (hη : ∀ j, 0 < η j) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hb : ∀ j, η j ≤ Q*q^j)

include hη hQ hq hq₁ hb

private theorem decay : Tendsto η atTop (𝓝 0) := by
  simpa only [pow_zero,Real.rpow_one,one_mul] using
    tendsto_rare_geometric_polynomial η hη hQ hq hq₁ hb zero_lt_one 0

include b in
theorem moving_smears {u : EuclideanRealL2} {γ M : ℝ} (ha : 0 ≤ α) (ha' : α < 1)
    (hγ : 0 < γ) (hu : γ ≤ 1) (hm : 0 ≤ M)
    (hmor : ∀ y : Coordinates 4, ∀ r > 0, (∫ x in Metric.closedBall y r, (u x)^2) ≤ M*r^(2*γ))
    (c : Lens) (hc : ∀ y, k.value y*c.cut y = k.value y)
    (hw : Tendsto (fun j => w j-c.act (w j)) atTop (𝓝 0)) :
    Tendsto (fun j => ⟪w j,heatVector hB ((1-α)*(η j)^2) u⟫_ℝ) atTop
      (𝓝 (∫ y, h y*k.value y*u y)) := by
  obtain ⟨A,p,hA,hweighted⟩ := b
  let s (j : ℕ) := (1-α)*(η j)^2
  let t (j : ℕ) := α*(η j)^2
  let z (j : ℕ) := heatVector hB (s j) u
  let y (j : ℕ) := c.act (z j)
  have hs (j) : 0 < s j := mul_pos (sub_pos.mpr ha') (sq_pos_of_pos (hη _))
  have hl := (decay hη hQ hq hq₁ hb).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hl
  have hs' : Tendsto s atTop (𝓝 0) := by simpa only [mul_zero] using hl.const_mul (1-α)
  have ht' : Tendsto t atTop (𝓝 0) := by simpa only [mul_zero] using hl.const_mul α
  have hh : ∀ x, ‖c.cut x‖ ≤ 1 := fun x =>
    (Real.norm_of_nonneg (c.range x).1).trans_le (c.range x).2
  have he : boundedRealL2Multiply c.cut c.continuous.measurable zero_le_one hh = c.act := by
    ext1 f
    apply Lp.ext
    exact (boundedRealL2Multiply_coe c.continuous.measurable zero_le_one hh f).trans
      (c.action f).symm
  have hpair := smoothed_product k h u c.cut
    c.continuous.measurable zero_le_one hh hc z t ((heatVector_zero hB u).comp hs') ht'
  dsimp only at hpair
  simp_rw [he] at hpair
  obtain ⟨D,hD,hχ⟩ := exists_rareProfileWeight_bounds c.continuous c.compact
  obtain ⟨C,hC,hheat⟩ := heatFunction_bound hB hγ hu hm (fun y _ => hmor y _)
  let g (j : ℕ) (x : X) := c.cut x * heatFunction hB (s j) u x
  have hweight (j : ℕ) (x : Coordinates 4) :
      rareProfileWeight x * ‖g j x‖ ≤
        D * (C * ((η j)^γ / s j)) := by
    let r := Real.sqrt (s j)
    have hr : r ^ 2 = s j := Real.sq_sqrt (hs j).le
    have hr' : 0 < r := Real.sqrt_pos.mpr (hs j)
    have hrt : r ≤ η j := by
      refine le_of_sq_le_sq ?_ (hη j).le
      rw [hr]
      exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ ha)
    have hv := hheat x hr'
    rw [hr] at hv
    dsimp only [g]
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul (hχ x) (hv.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hr'.le hrt hγ.le) (hs j).le)
      hC)) (norm_nonneg _) hD
  have hlim := (tendsto_rare_geometric_polynomial η hη hQ hq hq₁ hb hγ p).const_mul
    (A*D*C/(1-α))
  rw [mul_zero] at hlim
  have hfirst : Tendsto (fun j => ⟪w j,y j⟫_ℝ) atTop (𝓝 (∫ x, h x*k.value x*u x)) := by
    refine hpair.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hlim)
    have hg : Continuous (g j) := c.continuous.mul (heatFunction_cont hB (hs j) u)
    have hcg : HasCompactSupport (g j) := c.compact.mul_right
    have hv : rareContinuousCompactLp (g j) hg hcg = y j := by
      have hz : ⇑(z j) =ᵐ[volume] heatFunction hB (s j) u := heatFunction_coe hB (hs j) u
      apply Lp.ext
      filter_upwards [rareContinuousCompactLp_coe (g j) hg hcg,hz,c.action (z j)] with x h₁ h₂ h₃
      unfold y
      rw [h₁,h₃,h₂]
    have hsj := hs j
    have hηj := hη j
    have h := hweighted j (g j) hg hcg _ (by positivity) (hweight j)
    rw [hv] at h
    rw [dist_comm,dist_eq_norm]
    refine h.trans_eq ?_
    unfold s
    have hpos := sub_pos.mpr ha'
    field_simp
    ring
  refine hfirst.congr_dist ?_
  have hl' := hw.norm.mul_const ‖u‖
  rw [norm_zero,zero_mul] at hl'
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hl'
  rw [dist_comm,dist_eq_norm]
  change ‖⟪w j,z j⟫_ℝ - ⟪w j,c.act (z j)⟫_ℝ‖ ≤ _
  rw [← c.symmetric,← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact heatVector_norm hB _ _

end Critical.Modes.Anisotropic
