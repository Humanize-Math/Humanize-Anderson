import Critical.AlarmBridgeLip

/-! Only the interior derivative of the actual measured scalar is needed. -/
noncomputable section
namespace Critical.Secant
open Set Filter Topology MeasureTheory
open scoped Interval NNReal
set_option maxHeartbeats 175000

theorem measured_interval {F : ℝ → ℝ} {B : ℝ}
    (hl : ∃ K : ℝ≥0, LipschitzOnWith K F (Icc 0 1))
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → |deriv F t| ≤ B) :
    |F 1-F 0| ≤ B := by
  obtain ⟨K,hK⟩ := hl
  let f := fun t => F (Mass.clamp 0 1 t)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = F t := by
    rw [show f t = F (Mass.clamp 0 1 t) from rfl,Mass.clamp_id ht]
  have hf : LipschitzWith K f := Mass.clamp_lip zero_le_one hK
  have hp : Piece f 0 B := by
    refine ⟨hf.continuous,⟨K,hf.lipschitzOnWith⟩,deriv f,
      hf.ae_differentiableAt_real.mono (fun _ h => h.hasDerivAt),?_⟩
    have hne : ∀ᵐ t : ℝ, t ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hd,hne] with t ht hn
    intro hi
    rw [uIoc_of_le zero_le_one] at hi
    have hu : t ∈ Ioo (0:ℝ) 1 := ⟨hi.1,hi.2.lt_of_ne hn⟩
    have hv : f =ᶠ[𝓝 t] F := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
      exact he _ (Ioo_subset_Icc_self hs)
    rw [sub_zero,Real.norm_eq_abs,hv.deriv_eq]
    exact ht hu
  have h := hp.bound
  rwa [sub_zero,Real.norm_eq_abs,he 1 (right_mem_Icc.mpr zero_le_one),
    he 0 (left_mem_Icc.mpr zero_le_one)] at h

theorem two_meter_errors {N β ρ x y p q : ℝ}
    (hn : 0 < N) (hb : ρ < β/120) (hβ : 0 < β)
    (hx : |p-x| ≤ Real.exp (-(β*(N*2))/60)/16)
    (hy : |q-y| ≤ Real.exp (-(β*(N*2))/60)/16)
    (h : |q-p| ≤ Real.exp (-(β*N)/30)/2) :
    |y-x| ≤ Real.exp (-ρ*N)^2 := by
  have he : Real.exp (-(β*N)/30) ≤ Real.exp (-ρ*N)^2 := by
    rw [sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_lt_mul_of_pos_right hb hn,mul_pos hβ hn]
  rw [show -(β*(N*2))/60 = -(β*N)/30 by ring] at hx hy
  rw [abs_sub_comm q y] at hy
  linarith only [abs_sub_le y q x,abs_sub_le q p x,hx,hy,h,he,Real.exp_pos (-(β*N)/30)]

end Critical.Secant
