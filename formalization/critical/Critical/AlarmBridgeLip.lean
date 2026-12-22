import Critical.MassSurface
import Mathlib.Analysis.BoundedVariation

/-! A continuous stopped measurement inherits the Lipschitz bound of
the terminal measurement on the mass interval. Early exits contribute
only the saturated values, irrespective of how their times vary. -/
noncomputable section
namespace Critical.Secant.Mass
open Filter Set Topology MeasureTheory
open scoped NNReal Interval

variable {l r b : ℝ} {K : ℝ≥0} {F G : ℝ → ℝ}
set_option maxHeartbeats 320000

private theorem clipped_one_side (hc : ContinuousOn F (Icc l r))
    (hb : ∀ t ∈ Icc l r, |F t| ≤ b)
    (he : ∀ t ∈ Icc l r, |F t| < b → F t = G t)
    (hg : LipschitzOnWith K G (Icc l r)) {x y : ℝ}
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    F y - F x ≤ (K:ℝ)*dist x y := by
  by_contra! h
  let e := (F y - F x - (K:ℝ)*dist x y)/4
  have hp : 0 < e := div_pos (sub_pos.mpr h) (by norm_num)
  have hn : 0 ≤ (K:ℝ)*dist x y := mul_nonneg K.property (dist_nonneg (x := x) (y := y))
  have hh : F x + e < F y - e := by unfold e; linarith! only [hn,h]
  have hi : Set.uIcc x y ⊆ Icc l r := uIcc_subset_Icc hx hy
  have pick (w : ℝ) (hw : w ∈ Ioo (F x) (F y)) :
      ∃ v ∈ uIcc x y, G v = w := by
    obtain ⟨v,hv,heq⟩ := intermediate_value_uIcc (hc.mono hi)
      (show w ∈ uIcc (F x) (F y) by
        rw [uIcc_of_le (hw.1.trans hw.2).le]
        exact Ioo_subset_Icc_self hw)
    have hw' : |F v| < b := by
      rw [heq]
      exact abs_lt.mpr ⟨(abs_le.mp (hb x hx)).1.trans_lt hw.1,
        hw.2.trans_le (abs_le.mp (hb y hy)).2⟩
    exact ⟨v,hv,(he _ (hi hv) hw').symm.trans heq⟩
  obtain ⟨u,hu,hu'⟩ := pick (F x+e) ⟨by linarith,by linarith⟩
  obtain ⟨v,hv,hv'⟩ := pick (F y-e) ⟨by linarith,by linarith⟩
  have hu'v : dist v u ≤ dist x y := by
    rw [Real.dist_eq,Real.dist_eq]
    rcases le_total x y with hxy|hyx
    · rw [uIcc_of_le hxy] at hu hv
      rw [abs_of_nonpos (sub_nonpos.mpr hxy),abs_le]
      constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
    · rw [uIcc_of_ge hyx] at hu hv
      rw [abs_of_nonneg (sub_nonneg.mpr hyx),abs_le]
      constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  have hl := (hg.dist_le_mul _ (hi hv) _ (hi hu)).trans (mul_le_mul_of_nonneg_left hu'v K.property)
  rw [hv',hu',Real.dist_eq,abs_of_pos (sub_pos.mpr hh)] at hl
  unfold e at hl
  linarith! only [hl,h]

theorem clipped_lip (hc : ContinuousOn F (Icc l r))
    (hb : ∀ t ∈ Icc l r, |F t| ≤ b)
    (he : ∀ t ∈ Icc l r, |F t| < b → F t = G t)
    (hg : LipschitzOnWith K G (Icc l r)) : LipschitzOnWith K F (Icc l r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq,abs_le]
  have h := clipped_one_side hc hb he hg hy hx
  rw [dist_comm y x] at h
  exact ⟨by linarith only [clipped_one_side hc hb he hg hx hy],h⟩

def clamp (l r x : ℝ) := min (max x l) r

theorem clamp_mem (hl : l ≤ r) (x : ℝ) : clamp l r x ∈ Icc l r :=
  ⟨le_min (le_max_right _ _) hl,min_le_right _ _⟩

theorem clamp_id {x : ℝ} (hx : x ∈ Icc l r) : clamp l r x = x := by
  rw [clamp,max_eq_left hx.1,min_eq_left hx.2]

theorem clamp_lip (hl : l ≤ r) (hf : LipschitzOnWith K F (Icc l r)) :
    LipschitzWith K (fun x => F (clamp l r x)) := by
  have hc : LipschitzWith 1 (clamp l r) := (LipschitzWith.id.max_const l).min_const r
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hd := hc.dist_le_mul x y
  rw [NNReal.coe_one,one_mul] at hd
  exact (hf.dist_le_mul _ (clamp_mem hl x) _ (clamp_mem hl y)).trans
    (mul_le_mul_of_nonneg_left hd K.property)

theorem slope_from_terminal {κ x y : ℝ}
    (hf : LipschitzWith K F)
    (he : ∀ c ∈ Icc x y, F =ᶠ[𝓝 c] G)
    (hd : ∀ᵐ c : ℝ, c ∈ Icc x y → deriv G c ≤ -κ) :
    Slope F κ x y := by
  have hD : ∀ᵐ c : ℝ, HasDerivAt F (deriv F c) c :=
    hf.ae_differentiableAt_real.mono fun _ h => h.hasDerivAt
  have hi : IntervalIntegrable (deriv F) volume x y :=
    (intervalIntegrable_const (c := (K : ℝ))).mono_fun' (measurable_deriv F).aestronglyMeasurable
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hf)
  refine ⟨K,deriv F,hf.continuous,hf.lipschitzOnWith,hD,hi,?_⟩
  filter_upwards [hd] with c hc
  intro ht
  rw [(he c ht).deriv_eq]
  exact hc ht

end Critical.Secant.Mass

