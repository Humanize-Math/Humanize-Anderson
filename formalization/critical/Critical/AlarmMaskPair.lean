import Critical.AlarmMaskWeak
import FixedMass.RareProfilePairing
import FixedMass.RareMorreyHeat

/-! The selected weighted estimate also handles a moving second
input at the exact compensated heat time. Its local size is
controlled by Morrey decay. No rate of strong heat continuity
for the unknown weak solution is required. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000



def Smears (k : RareWeakPDETest) (h : EuclideanRealL2) (w : ℕ → EuclideanRealL2)
    (η : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ (A : ℝ) (p : ℕ), 0 ≤ A ∧ RareProfileWeightedError k h w η α A p

namespace Smears

variable {k : RareWeakPDETest} {h : EuclideanRealL2} {w : ℕ → EuclideanRealL2}
    {η : ℕ → ℝ} {α Q q : ℝ} (b : Smears k h w η α)
    (hη : ∀ j, 0 < η j) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hb : ∀ j, η j ≤ Q*q^j)

include hη hQ hq hq₁ hb

private theorem decay : Tendsto η atTop (𝓝 0) := by
  simpa only [pow_zero,Real.rpow_one,one_mul] using
    tendsto_rare_geometric_polynomial η hη hQ hq hq₁ hb zero_lt_one 0

include b

theorem fixed (g : RareWeakPDETest) :
    Tendsto (fun j => ⟪w j,g.asLp⟫_ℝ) atTop (𝓝 (∫ x, h x * k.value x * g.asLp x)) := by
  obtain ⟨A,p,_,hw⟩ := b
  obtain ⟨D,hD,hh⟩ := exists_rareProfileWeight_bounds g.smooth.continuous g.compact
  have ht := ((decay hη hQ hq hq₁ hb).pow 2).const_mul α
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at ht
  let χ := fun _ : Coordinates 4 => (1:ℝ)
  have hc : ∀ y, ‖χ y‖ ≤ 1 := fun _ => (norm_one (α := ℝ)).le
  have h := tendsto_rareSmoothed_localDistributionPairing k h g.asLp χ
    measurable_const zero_le_one hc (fun _ => mul_one _) (fun _ => 0) _
    tendsto_const_nhds ht
  have he : boundedRealL2Multiply χ measurable_const zero_le_one hc
      (rareEuclideanHeatAtTime 0 g.asLp) = g.asLp := by
    rw [rareEuclideanHeatAtTime,dif_neg (lt_irrefl _),ContinuousLinearMap.one_apply]
    apply Lp.ext
    filter_upwards [boundedRealL2Multiply_coe (show Measurable χ from measurable_const)
      zero_le_one hc g.asLp] with y hy
    exact hy.trans (one_mul _)
  dsimp only at h
  simp_rw [he] at h
  refine h.congr_dist ?_
  have hlim := (tendsto_rare_geometric_polynomial η hη hQ hq hq₁ hb
    (by norm_num : (0:ℝ) < 2) p).const_mul (A*D)
  simp only [mul_zero,Real.rpow_two] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hlim
  rw [dist_comm,dist_eq_norm]
  exact (hw j g.value g.smooth.continuous g.compact D hD hh).trans_eq (by ring)

theorem moving {u : EuclideanRealL2} {ω M : ℝ} (ha : 0 ≤ α) (ha' : α < 1)
    (hω : 0 < ω) (hu : ω ≤ 1) (hm : 0 ≤ M)
    (hmor : ∀ y : Coordinates 4, ∀ r > 0, (∫ x in Metric.closedBall y r, (u x)^2) ≤ M*r^(2*ω))
    (c : Lens) (hc : ∀ y, k.value y*c.cut y = k.value y)
    (hw : Tendsto (fun j => w j-c.act (w j)) atTop (𝓝 0)) :
    Tendsto (fun j => ⟪w j,rareEuclideanHeatAtTime ((1-α)*(η j)^2) u⟫_ℝ) atTop
      (𝓝 (∫ y, h y*k.value y*u y)) := by
  obtain ⟨A,p,hA,hweighted⟩ := b
  let s (j : ℕ) := (1-α)*(η j)^2
  let t (j : ℕ) := α*(η j)^2
  let z (j : ℕ) := rareEuclideanHeatAtTime (s j) u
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
  have hpair := tendsto_rareSmoothed_localDistributionPairing k h u c.cut
    c.continuous.measurable zero_le_one hh hc s t hs' ht'
  dsimp only at hpair
  simp_rw [he] at hpair
  obtain ⟨D,hD,hχ⟩ := exists_rareProfileWeight_bounds c.continuous c.compact
  obtain ⟨C,hC,hheat⟩ := exists_rareEuclideanHeat_pointwise_of_morrey
  have hweight (j : ℕ) (x : Coordinates 4) :
      rareProfileWeight x * ‖rareCutoffHeatProbe c.cut (s j) u x‖ ≤
        D * (Real.sqrt (C*M) * ((η j)^ω / s j)) := by
    let r := Real.sqrt (s j)
    have hr : r ^ 2 = s j := Real.sq_sqrt (hs j).le
    have hr' : 0 < r := Real.sqrt_pos.mpr (hs j)
    have hrt : r ≤ η j := by
      refine le_of_sq_le_sq ?_ (hη j).le
      rw [hr]
      exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ ha)
    have hv := hheat u hω.le hu hm (fun y _ => hmor y _) x hr'
    rw [hr] at hv
    rw [rareCutoffHeatProbe,norm_mul,← mul_assoc]
    exact mul_le_mul (hχ x) (hv.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hr'.le hrt hω.le) (hs j).le)
      (Real.sqrt_nonneg _))) (norm_nonneg _) hD
  have hlim := (tendsto_rare_geometric_polynomial η hη hQ hq hq₁ hb hω p).const_mul
    (A*D*Real.sqrt (C*M)/(1-α))
  rw [mul_zero] at hlim
  have hfirst : Tendsto (fun j => ⟪w j,y j⟫_ℝ) atTop (𝓝 (∫ x, h x*k.value x*u x)) := by
    refine hpair.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hlim)
    let g := rareCutoffHeatProbe c.cut (s j) u
    have hg : Continuous g := rareCutoffHeatProbe_continuous c.continuous (hs j) u
    have hcg : HasCompactSupport g := rareCutoffHeatProbe_compact c.compact _ _
    have hv : rareContinuousCompactLp g hg hcg = y j := by
      have hz : ⇑(z j) =ᵐ[volume] rareEuclideanHeatFn (s j) u := by
        unfold z
        rw [rareEuclideanHeatAtTime,dif_pos (hs j)]
        exact rareEuclideanHeat_coe (hs j) u
      apply Lp.ext
      filter_upwards [rareContinuousCompactLp_coe g hg hcg,hz,c.action (z j)] with x h₁ h₂ h₃
      unfold y
      rw [h₁,h₃,h₂]
      rfl
    have hsj := hs j
    have hηj := hη j
    have h := hweighted j g hg hcg _ (by positivity) (hweight j)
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
  exact ((rareEuclideanHeatAtTime (s j)).le_of_opNorm_le
    (rareEuclideanHeatAtTime_norm_le _) _).trans_eq (one_mul _)

end Smears
end Critical.Shield.Alarm

