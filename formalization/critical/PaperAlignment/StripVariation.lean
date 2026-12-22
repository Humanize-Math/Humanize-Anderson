import Critical.StripSensors
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! A one-sided local comparison at all nearby base points controls
both signs of the difference quotient and the full path variation. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Topology
open scoped ENNReal
set_option maxHeartbeats 550000

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace X] {F : E → X} {x v : E} {V a b : ℝ}

theorem LocalRay.two_sided (h : LocalRay F x v V) (r : ℝ) (hr : V < r) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), dist (F (x+u • v)) (F x) / |u| ≤ r := by
  obtain ⟨s,hs,hh⟩ := h r hr
  have ht : Tendsto (fun u : ℝ => x+u • v) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using
      (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun u : ℝ => x+u • v)).continuousWithinAt
          (s := {0}ᶜ) (x := 0) |>.tendsto
  have hab : Tendsto (abs : ℝ → ℝ) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_abs_nhdsNE_zero
  filter_upwards [hab.eventually hh, ht.eventually hs, self_mem_nhdsWithin] with u hu hx hne
  have hn : u ≠ 0 := hne
  rw [div_le_iff₀ (abs_pos.mpr hn)]
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hb := hu _ hx
    rw [abs_of_neg hneg,neg_smul,add_neg_cancel_right,dist_comm] at hb
    rwa [abs_of_neg hneg]
  · have hb := hu x (mem_of_mem_nhds hs)
    rw [abs_of_pos hpos] at hb ⊢
    exact hb

theorem LocalRay.limsup (h : LocalRay F x v V) :
    Filter.limsup (fun u : ℝ => dist (F (x+u • v)) (F x) / |u|) (𝓝[≠] 0) ≤ V := by
  by_contra! ht
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  apply not_le_of_gt hr'
  refine limsup_le_of_le ?_ (h.two_sided r hr)
  exact isCoboundedUnder_le_of_le _ (fun _ => div_nonneg dist_nonneg (abs_nonneg _))

theorem Slow.subinterval {g : ℝ → X} (h : Slow g a b V)
    {r t : ℝ} (ha : a ≤ r) (hb : t ≤ b) : Slow g r t V :=
  ⟨h.1.mono (Icc_subset_Icc ha hb), fun u hu =>
    h.2 u ⟨ha.trans hu.1,hu.2.trans_le hb⟩⟩

theorem Slow.total_variation {g : ℝ → X} (h : Slow g a b V) (hv : 0 ≤ V) :
    eVariationOn g (Icc a b) ≤ ENNReal.ofReal (V*(b-a)) := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n,u,hm,hu⟩
  change (∑ i ∈ Finset.range n, edist (g (u (i+1))) (g (u i))) ≤ _
  simp_rw [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, V*(u (i+1)-u i) :=
      Finset.sum_le_sum fun i _ =>
        (h.subinterval (hu i).1 (hu (i+1)).2).cost (hm (Nat.le_succ i))
    _ = V*(u n-u 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub (hu n).2 (hu 0).1) hv

namespace Sensors
variable (s : Sensors E) {D : Set (ℝ × E × E)} {w : StripField E}

theorem two_sided (hw : s.Works D w) {y : ℝ × E × E} (hy : y ∈ D)
    (i : s.ι) (hi : y ∈ s.use i) :
    Filter.limsup (fun u : ℝ => dist (s.read i (y+u • direction (w.joint y)))
      (s.read i y) / |u|) (𝓝[≠] 0) ≤ s.rate i :=
  ((hw y hy).2 i hi).limsup

theorem total_variation (hw : s.Works D w) (i : s.ι) (hv : 0 ≤ s.rate i)
    (γ : ℝ → ℝ × E × E) (hd : ∀ t ∈ Icc a b, HasDerivAt γ (direction (w.joint (γ t))) t)
    (hl : ∀ t ∈ Icc a b, NearLip (s.read i) (γ t))
    (hγ : ∀ t ∈ Icc a b, γ t ∈ D ∩ s.use i) :
    eVariationOn (s.read i ∘ γ) (Icc a b) ≤ ENNReal.ofReal (s.rate i * (b-a)) := by
  apply Slow.total_variation _ hv
  refine slow_of_rays hd hl ?_
  intro t ht
  obtain ⟨h₁,h₂⟩ := hγ t (Ico_subset_Icc_self ht)
  exact ((hw _ h₁).2 i h₂).ray

end Sensors
end Critical.Trajectory
