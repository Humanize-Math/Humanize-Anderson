import Critical.FastSample

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastCompactOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

/- Only compactness of the union of the images of one unit ball
and symmetry are used, not reflexivity of the operator space. -/
namespace Tight
variable {T : ℕ → Op} {K : Set E₀} {ε : ℝ}

theorem vector {R : Op} (hp : 0 < ε) (h : ε ≤ ‖R‖) :
    ∃ f : E₀, ‖f‖ = 1 ∧ ε/2 < ‖R f‖ := by
  by_contra! hh
  refine (not_le_of_gt (half_lt_self hp)) (h.trans
    (ContinuousLinearMap.opNorm_le_bound R (half_pos hp).le ?_))
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hu' := norm_pos_iff.mpr hu
  have hb := hh ((‖u‖:ℂ)⁻¹ • u) (by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hu'.le,inv_mul_cancel₀ hu'.ne'])
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hu'.le,
    inv_mul_le_iff₀ hu',mul_comm] at hb
  exact hb

theorem null_of_entries (u : E₀) (h : ∀ k : I, ⟪e k,u⟫_ℂ = 0) : u = 0 := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,h,map_zero]
  rfl

theorem zero_limit (hk : IsCompact K) (hs : ∀ n, Symmetric (T n))
    (hK : ∀ n, ∀ u : E₀, ‖u‖ = 1 → T n u ∈ K)
    (h : ∀ i j : I, Tendsto (fun n => ⟪e i,T n (e j)⟫_ℂ) atTop (𝓝 0))
    {u : ℕ → E₀} (hu : ∀ n, ‖u n‖ = 1)
    {v : E₀} (hv : Tendsto (fun n => T n (u n)) atTop (𝓝 v)) :
    v = 0 := by
  apply null_of_entries
  intro j
  obtain ⟨w,_,r,hr,hw⟩ := hk.tendsto_subseq (fun n =>
    hK n (e j) ((torusOperatorMode_orthonormal 1).norm_eq_one j))
  have he : w = 0 := by
    refine null_of_entries w fun i => ?_
    exact tendsto_nhds_unique (((innerSL ℂ (e i)).continuous.tendsto w).comp hw)
      ((h i j).comp hr.tendsto_atTop)
  subst w
  have hz : Tendsto (fun n => ⟪e j,T (r n) (u (r n))⟫_ℂ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => ‖T (r n) (e j)‖) atTop (𝓝 0) from
        by simpa only [Function.comp_apply,norm_zero] using hw.norm)
    rw [← hs]
    simpa only [hu,mul_one] using norm_inner_le_norm (𝕜 := ℂ) (T (r n) (e j)) (u (r n))
  exact tendsto_nhds_unique (((innerSL ℂ (e j)).continuous.tendsto v).comp
    (hv.comp hr.tendsto_atTop)) hz

theorem no_separation (hk : IsCompact K) (hs : ∀ n, Symmetric (T n))
    (hK : ∀ n, ∀ u : E₀, ‖u‖ = 1 → T n u ∈ K)
    (h : ∀ i j : I, Tendsto (fun n => ⟪e i,T n (e j)⟫_ℂ) atTop (𝓝 0))
    (hp : 0 < ε) (hm : ∀ n, ε ≤ ‖T n‖) : False := by
  choose u hu h₀ using fun n => vector hp (hm n)
  obtain ⟨v,_,r,hr,hv⟩ := hk.tendsto_subseq (fun n => hK n (u n) (hu n))
  have he : v = 0 := zero_limit (T := T ∘ r) hk (fun n => hs (r n))
    (fun n => hK (r n)) (fun i j => (h i j).comp hr.tendsto_atTop)
    (u := u ∘ r) (fun n => hu (r n)) hv
  subst v
  have hh : ε/2 ≤ ‖(0:E₀)‖ := le_of_tendsto_of_tendsto tendsto_const_nhds hv.norm
    (.of_forall fun n => (h₀ (r n)).le)
  exact (not_le_of_gt (half_pos hp)) (by simpa only [norm_zero] using hh)

theorem cauchy (hk : IsCompact K)
    (hK : ∀ᶠ n in atTop, Symmetric (T n) ∧ ∀ u : E₀, ‖u‖ = 1 → T n u ∈ K)
    (h : ∀ i j : I, CauchySeq (fun n => ⟪e i,T n (e j)⟫_ℂ)) :
    CauchySeq T := by
  rw [Metric.cauchySeq_iff]
  intro ε hp
  by_contra! hh
  obtain ⟨N,hN⟩ := eventually_atTop.1 hK
  choose m hm n hn h₀ using fun i => hh (max N i)
  apply no_separation (T := fun i => T (m i) - T (n i))
    (hk.prod hk |>.image (continuous_fst.sub continuous_snd)) _ _ _ hp
    (fun i => (h₀ i).trans_eq (dist_eq_norm _ _))
  · intro i x y
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
      inner_sub_left,inner_sub_right,(hN _ (le_trans (le_max_left _ _) (hm i))).1,
      (hN _ (le_trans (le_max_left _ _) (hn i))).1]
  · intro i u hu
    exact ⟨(T (m i) u,T (n i) u),
      ⟨(hN _ (le_trans (le_max_left _ _) (hm i))).2 u hu,
      (hN _ (le_trans (le_max_left _ _) (hn i))).2 u hu⟩,rfl⟩
  intro i j
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (h i j)
  have hu : Tendsto m atTop atTop := tendsto_atTop_mono
    (fun i => (le_max_right _ i).trans (hm i)) tendsto_id
  have hv : Tendsto n atTop atTop := tendsto_atTop_mono
    (fun i => (le_max_right _ i).trans (hn i)) tendsto_id
  simpa only [ContinuousLinearMap.sub_apply,inner_sub_right,Function.comp_apply,sub_self] using
    (hw.comp hu).sub (hw.comp hv)

end Tight
end Critical.LinearFlow.Meter

