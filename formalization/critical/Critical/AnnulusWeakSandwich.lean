import Critical.AnnulusWeakGauge

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularWeakSandwichFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000


variable {ι : Type*} {l : Filter ι} {K : ℝ} {T : ι → Operator}


open Shield.Method.Vary.Lens.Annular

variable {R : Operator}

theorem compact_image (hc : IsCompactOperator R)
    (hs : ∀ x y, ⟪R x,y⟫_ℂ = ⟪x,R y⟫_ℂ) (hb : ∀ᶠ i in l, ‖T i‖ ≤ K)
    (h : weak T l 0) (x : UnitTorusL2) : Tendsto (fun i => (R * T i) x) l (𝓝 0) := by
  obtain ⟨S,hS,he⟩ := hc.image_closedBall_subset_compact (K*‖x‖)
  refine hS.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hb] with i hi
    apply he
    refine Set.mem_image_of_mem _ ?_
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ((T i).le_opNorm x).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  intro z _ hz
  apply ext_inner_right ℂ
  intro y
  let f (z : UnitTorusL2) := ⟪z,y⟫_ℂ
  have hf : Continuous f := continuous_id.inner continuous_const
  have hm := hz.continuousAt_comp hf.continuousAt
  have ht : Tendsto (f ∘ (fun i => (R * T i) x)) l (𝓝 ⟪(0:UnitTorusL2),y⟫_ℂ) := by
    simpa only [f,Function.comp_def,ContinuousLinearMap.mul_apply,hs,
      ContinuousLinearMap.zero_apply,inner_zero_left] using (h x (R y))
  exact eq_of_nhds_neBot ((mapClusterPt_def.mp hm).mono ht)

theorem compact_sandwich {D : Operator} (hc : IsCompactOperator R)
    (hs : ∀ x y, ⟪R x,y⟫_ℂ = ⟪x,R y⟫_ℂ) (hk : 0 ≤ K) (hb : ∀ᶠ i in l, ‖T i‖ ≤ K)
    (h : weak T l D) : Tendsto (fun i => R * T i * R) l (𝓝 (R * D * R)) := by
  let S := fun i => T i - D
  have hu : ∀ᶠ i in l, ‖S i‖ ≤ K + ‖D‖ :=
    hb.mono fun i hi => (norm_sub_le (T i) D).trans (add_le_add hi (le_refl ‖D‖))
  have he : weak S l 0 := by
    intro x y
    simpa only [S,ContinuousLinearMap.zero_apply,ContinuousLinearMap.sub_apply,
      inner_sub_left,inner_zero_left,sub_self] using
      (h x y).sub (tendsto_const_nhds (x:=⟪D x,y⟫_ℂ))
  have hg (x) := compact_image hc hs hu he x
  have hh : ∀ᶠ i in l, ‖R * S i‖ ≤ ‖R‖ * (K + ‖D‖) + 1 := by
    filter_upwards [hu] with i hi
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hd := compact_test (T:=fun i => R * S i) hc (by positivity) hh hg
  simpa only [S,mul_sub,sub_mul,sub_add_cancel,zero_add] using
    hd.add (tendsto_const_nhds (x:=R * D * R))

end Critical.Tangent.Cylindrical
