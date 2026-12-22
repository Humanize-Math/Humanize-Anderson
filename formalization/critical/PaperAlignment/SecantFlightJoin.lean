import PaperAlignment.SecantAssembly

noncomputable section
namespace Critical.LinearFlow.GridLine
open MeasureTheory Set Filter Topology Secant Coordinates
open scoped NNReal Interval
set_option maxHeartbeats 540000

variable {N K W δ D ξ ε C κ : ℝ} {a m G : Kinetic} {v : Fast} {i k : ℕ}

theorem integrate_velocity {f : ℝ → Fast} {U : ℝ}
    (h : ∃ H : ℝ≥0, LipschitzOnWith H f (Icc 0 1))
    (hd : ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → ‖deriv f r - v‖ ≤ U) :
    ∃ g : ℝ → Fast, (∀ t ∈ Icc (0:ℝ) 1, g t = f t) ∧ Secant.Piece g v U := by
  obtain ⟨H,hH⟩ := h
  let g := fun t => f (Secant.Mass.clamp 0 1 t)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g t = f t := by
    unfold g
    rw [Secant.Mass.clamp_id ht]
  have hl : LipschitzWith 1 (Secant.Mass.clamp 0 1) :=
    (LipschitzWith.id.max_const (0:ℝ)).min_const 1
  have hf : LipschitzWith H g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hw := hl.dist_le_mul x y
    rw [NNReal.coe_one,one_mul] at hw
    exact (hH.dist_le_mul _ (Secant.Mass.clamp_mem zero_le_one x) _
      (Secant.Mass.clamp_mem zero_le_one y)).trans (mul_le_mul_of_nonneg_left hw H.property)
  refine ⟨g,he,hf.continuous,⟨H,hf.lipschitzOnWith⟩,deriv g,
    hf.ae_differentiableAt_real.mono (fun _ hh => hh.hasDerivAt),?_⟩
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [hd,hne] with t ht hn
  intro hi
  rw [uIoc_of_le zero_le_one] at hi
  have hu : t ∈ Ioo (0:ℝ) 1 := ⟨hi.1,hi.2.lt_of_ne hn⟩
  have hv : g =ᶠ[𝓝 t] f := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u hu'
    exact he _ (Ioo_subset_Icc_self hu')
  rw [hv.deriv_eq]
  exact ht hu

theorem join_velocity {y : ℝ} {F : ℕ → ℝ → Fast} {u : ℕ → Fast}
    {H E : ℝ} (hk : 0 < k)
    (h : ∀ i < k, ∃ P : ℝ≥0, LipschitzOnWith P (F i) (Icc 0 1))
    (h₁ : ∀ i < k, ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      ‖deriv (F i) r - part k • Secant.normalize N y G‖ ≤
        E * Secant.weight N (part k*y) (part k • G))
    (hs : ∀ i < k, ‖u (i+1)-F i 1‖ + ‖F i 0-u i‖ ≤ H) :
    Secant.Chain (u 0) (u k) (Secant.normalize N y G) (E*Secant.weight N y G) (k*H) := by
  classical
  have hf i hi := integrate_velocity (h i hi) (h₁ i hi)
  choose! g hg using hf
  refine ⟨k,u,g,fun _ => part k,fun _ => H,rfl,rfl,?_,?_,?_⟩
  · simp [part,Finset.sum_const,Finset.card_range,nsmul_eq_mul,hk.ne']
  · simp [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  intro i hi
  obtain ⟨he,hp⟩ := hg i hi
  have hh : 0 ≤ part k := by unfold part; positivity
  have hw : Secant.weight N (part k*y) (part k • G) = part k * Secant.weight N y G := by
    rw [Secant.weight,Secant.weight,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hh]
    ring
  refine ⟨hh,?_,?_⟩
  · rw [hw,mul_left_comm _ (part k)] at hp
    exact hp
  · rw [he _ (right_mem_Icc.mpr zero_le_one),he _ (left_mem_Icc.mpr zero_le_one)]
    exact hs i hi

end Critical.LinearFlow.GridLine
