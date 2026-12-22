import Critical.PivotReadings

/-! A square affine response mapping the unit ball strictly inside itself
after subtracting its identity part. The argument uses only linearity. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open Filter Set Topology
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem on_sphere {T : (ℝ × E) →ₗ[ℝ] E}
    (h : ∀ x : E, ‖x‖ ≤ 1 → ‖T (1,x) - x‖ ≤ 1/2)
    {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) {x : E} (hx : ‖x‖ = 1) :
    T (l,x) ≠ 0 := by
  intro hz
  have hp := h x hx.le
  have hm := h (-x) (by rw [norm_neg,hx])
  have he : T (l,x) - x =
      ((1+l)/2) • (T (1,x)-x) - ((1-l)/2) • (T (1,-x)-(-x)) := by
    have e : (l,x) = ((1+l)/2) • ((1:ℝ),x) - ((1-l)/2) • ((1:ℝ),-x) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
        ring
      simp only [Prod.snd_sub,Prod.smul_snd,smul_neg,sub_neg_eq_add,← add_smul]
      rw [show (1+l)/2+(1-l)/2 = (1:ℝ) by ring,one_smul]
    conv_lhs => lhs; rw [e,map_sub,map_smul,map_smul]
    simp only [smul_sub,smul_neg]
    module
  have h₁ := (norm_sub_le _ _).trans (add_le_add
    (norm_smul_le ((1+l)/2) (T (1,x)-x)) (norm_smul_le ((1-l)/2) (T (1,-x)-(-x))))
  rw [← he,hz,zero_sub,norm_neg,hx,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith only [hl.1] : 0 ≤ (1+l)/2),
    abs_of_nonneg (by linarith only [hl.2] : 0 ≤ (1-l)/2)] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left hp (by linarith only [hl.1] : 0 ≤ (1+l)/2),
    mul_le_mul_of_nonneg_left hm (by linarith only [hl.2] : 0 ≤ (1-l)/2)]

theorem square [FiniteDimensional ℝ E] (T : (ℝ × E) →ₗ[ℝ] E)
    (h : ∀ x : E, ‖x‖ ≤ 1 → ‖T (1,x) - x‖ ≤ 1/2) :
    ∃ x : E, T (1,x) = 0 ∧ ‖x‖ < 1 ∧ ∀ y, T (1,y) = 0 → y=x := by
  have small (l : ℝ) (x : E) (hz : T (l,x) = 0) (hl : l ∈ Icc (0:ℝ) ‖x‖) : x = 0 := by
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    have hs : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    have hh : ‖x‖⁻¹*l ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (inv_nonneg.mpr hp.le) hl.1,
        (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact hl.2)⟩
    apply on_sphere h hh hs
    change T (‖x‖⁻¹ • (l,x)) = 0
    rw [map_smul,hz,smul_zero]
  let R := T.comp (LinearMap.inr ℝ ℝ E)
  have hi : Function.Injective R := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    exact small 0 x hx ⟨le_rfl,norm_nonneg _⟩
  have he (x : E) : T (1,x) = T (1,0) + R x := by
    change _ = T (1,0) + T (0,x)
    rw [← map_add]
    simp
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi (-T (1,0))
  have hz : T (1,x) = 0 := by rw [he,hx,add_neg_cancel]
  refine ⟨x,hz,?_,?_⟩
  · by_contra! hle
    rw [small 1 x hz ⟨zero_le_one,hle⟩,norm_zero] at hle
    norm_num at hle
  intro y hy
  rw [he] at hy
  exact hi ((eq_neg_of_add_eq_zero_right hy).trans hx.symm)

end Critical.Tangent.Match.ShapeSolve
