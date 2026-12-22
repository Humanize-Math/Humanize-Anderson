import Critical.AlarmBridgeAnchor

/-! Reconstruction of a tangent piece from the fixed-cutoff
directional calculation and the mixed measurement estimate. -/
noncomputable section
namespace Critical.LinearFlow.GridLine
open MeasureTheory Set Filter Topology Secant Coordinates
open scoped NNReal Interval
set_option maxHeartbeats 320000

variable {N K W δ : ℝ} {a : Kinetic} {v : Fast} {M : ℝ → Kinetic → Fast}

def velocity (M : ℝ → Kinetic → Fast) (t : ℝ) (x : Kinetic) := deriv (fun s => M s x) t

structure Tests (M : ℝ → Kinetic → Fast) (a : Kinetic) (v : Fast) (W K N δ : ℝ) : Prop where
  regular : ∃ H : ℝ≥0, LipschitzOnWith H (fun t => M t 0) (Icc 0 1)
  anchored : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → AtAnchor (velocity M t a) v W K N (N^(-δ))
  mixed : ∃ ξ : ℝ, 2*ξ+δ ≤ 1/2 ∧ ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
    DifferentiableOn ℝ (velocity M t) (segment ℝ a 0) ∧
      ∀ u ∈ segment ℝ a 0, ‖fderivWithin ℝ (velocity M t) (segment ℝ a 0) u‖ ≤ K*N^(2*ξ)*W

theorem Tests.piece (d : Tests M a v W K N δ) (ha : ‖(0:Kinetic)-a‖ ≤ 2*N^(-(1/2:ℝ))) :
    ∃ f : ℝ → Fast, (∀ t ∈ Icc (0:ℝ) 1, f t = M t 0) ∧ Tangents f v 0 W K N δ := by
  obtain ⟨H,hH⟩ := d.regular
  let f := fun t => M (Mass.clamp 0 1 t) 0
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = M t 0 := by
    unfold f
    rw [Mass.clamp_id ht]
  have hc : LipschitzWith 1 (Mass.clamp 0 1) :=
    (LipschitzWith.id.max_const (0:ℝ)).min_const 1
  have hf : LipschitzWith H f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hd := hc.dist_le_mul x y
    rw [NNReal.coe_one,one_mul] at hd
    exact (hH.dist_le_mul _ (Mass.clamp_mem zero_le_one x) _ (Mass.clamp_mem zero_le_one y)).trans
      (mul_le_mul_of_nonneg_left hd H.property)
  obtain ⟨ξ,hξ,hh⟩ := d.mixed
  refine ⟨f,he,hf.continuous,⟨H,hf.lipschitzOnWith⟩,ξ,1/2,deriv f,hξ,
    hf.ae_differentiableAt_real.mono (fun _ hd => hd.hasDerivAt),?_⟩
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [d.anchored,hh,hne] with t ht ht' hn
  intro hi
  rw [uIoc_of_le zero_le_one] at hi
  have hu : t ∈ Ioo (0:ℝ) 1 := ⟨hi.1,hi.2.lt_of_ne hn⟩
  have hv : f =ᶠ[𝓝 t] (fun u => M u 0) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u hu'
    exact he _ (Ioo_subset_Icc_self hu')
  exact ⟨velocity M t,a,ht hu,hv.deriv_eq.symm,ha,ht' hu⟩

end Critical.LinearFlow.GridLine

