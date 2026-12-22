import Critical.TransitArcBackHalf

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime radius_deriv pos)
open Set Filter Topology
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j l : ℕ} {r t y K A : ℝ}

theorem fold_force (ht : t ≤ 2*r) (ha : 0 ≤ A)
    (hf : radiusTime (2*r)*‖F i (2*r)‖ ≤ A/4 + radiusTime (2*r)*‖Y i (2*r)‖/4) :
    radiusTime r*‖(2:ℝ) • foldAt F t i r‖ ≤ A/2 + radiusTime r*‖foldAt Y t i r‖/2 := by
  have he := fold_price F t i (2*r)
  have hy := fold_price Y t i (2*r)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he hy
  rw [norm_smul,Real.norm_of_nonneg zero_le_two]
  have hv := mul_le_mul_of_nonneg_left hf (Real.exp_pos (t-2*r)).le
  have hu := mul_le_of_le_one_left ha (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht))
  linarith only [he,hy,hv,hu]

theorem discounted (hm : Monotone tick)
    (hj : y ∈ Icc (tick j) (tick (j+1))) (ha : 0 ≤ A)
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u))
    (hf : Each tick i j r y (fun n u => radiusTime u*‖F n u‖ ≤
      A/4 + radiusTime u*‖Y n u‖/4))
    (hs : fees tick Y i j ≤ A/4)
    (hl : l ∈ Icc i j) (ht : t ∈ Icc (tick l) (tick (l+1))) (hy : t ∈ Icc r y)
    (he : Real.exp (t-y)*(radiusTime y*‖Y j y‖) ≤ A/4) :
    radiusTime t*‖Y l t‖ ≤ A := by
  have hh : Monotone (halfMesh tick) :=
    fun _ _ hab => div_le_div_of_nonneg_right (hm hab) zero_le_two
  have hu : Each (halfMesh tick) l j (t/2) (y/2) (fun n u =>
      HasDerivAt (foldAt Y t n) ((2:ℝ) • foldAt F t n u) u ∧
      radiusTime u*‖(2:ℝ) • foldAt F t n u‖ ≤
        A/2 + radiusTime u*‖foldAt Y t n u‖/2) := by
    intro n hn u h₀ h₁
    have hn' : n ∈ Icc i j := ⟨hl.1.trans hn.1,hn.2⟩
    unfold halfMesh at h₀
    have hx : 2*u ∈ Icc (tick n) (tick (n+1)) := by
      constructor <;> linarith only [h₀.1,h₀.2]
    have ht' : t ≤ 2*u := by linarith only [h₁.1]
    have hz : 2*u ∈ Icc r y := ⟨hy.1.trans ht',by linarith only [h₁.2]⟩
    exact ⟨fold_deriv (hd n hn' _ hx hz),fold_force ht' ha (hf n hn' _ hx hz)⟩
  have hw := half_mem ht
  have hh' := div_le_div_of_nonneg_right hy.2 zero_le_two
  have hp := backwards (Y:=foldAt Y t) (F:=fun n u => (2:ℝ) • foldAt F t n u)
    hh hw (half_mem hj) hl.2 hh' ha
    (fun n hn u hu' hv => (hu n hn u hu' hv).1)
    (fun n hn u hu' hv => (hu n hn u hu' hv).2)
    (by rw [fold_price];exact he) ((fold_fees hm hl.1 ht.2).trans hs)
    l ⟨le_rfl,hl.2⟩ _ hw (left_mem_Icc.mpr hh')
  simpa only [fold_price,sub_self,Real.exp_zero,one_mul] using hp

end Critical.Tangent.Cubic.Feed
