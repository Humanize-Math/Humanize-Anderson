import Critical.TransitArcBackTrace

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime radius_deriv pos)
open Set Filter Topology
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j l : ℕ} {r t y K A : ℝ}

theorem reverse_decay {B : ℝ} (hm : Monotone tick)
    (hj : y ∈ Icc (tick j) (tick (j+1))) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u))
    (hf : Each tick i j r y (fun n u => radiusTime u*‖F n u‖ ≤ A+B*Real.exp (r-u))) :
    Each tick i j r y (fun n u => radiusTime u*‖Y n u‖ ≤
      Real.exp (2*(u-y))*(radiusTime y*‖Y j y‖) + fees tick Y i j +
        (A+B*Real.exp (r-u))/2) := by
  intro l hl t ht hs
  let K := A+B*Real.exp (r-t)
  have hk : 0 ≤ K := by unfold K; positivity
  have he := mesh_price (Y:=Y) (F:=F) hm ht hj hs.2 hl.2 (reverse_deriv K)
    (fun n hn u hu hv => by
      have hn' : n ∈ Icc i j := ⟨hl.1.trans hn.1,hn.2⟩
      have hv' : u ∈ Icc r y := ⟨hs.1.trans hv.1,hv.2⟩
      refine ⟨hd n hn' u hu hv',?_⟩
      rw [le_div_iff₀ (pos u),mul_comm]
      exact (hf n hn' u hu hv').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (sub_le_sub_left hv.1 r)) hb)))
  have ht' := pos t

  have hm₀ : radiusTime t*‖Y l t‖ ≤ radiusTime t*‖Y j y - Y l t‖ + radiusTime t*‖Y j y‖ := by
    have hu := norm_add_le (Y l t - Y j y) (Y j y)
    rw [sub_add_cancel,norm_sub_rev] at hu
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hu ht'.le
  have heq : Real.exp (2*(t-y))*(radiusTime y*‖Y j y‖) = radiusTime t*‖Y j y‖ := by
    rw [← mul_assoc,radiusTime,radiusTime,pow_two,pow_two,← Real.exp_add,← Real.exp_add,
      ← Real.exp_add,show 2*(t-y)+(y+y) = t+t by ring]
  rw [heq]
  change _ ≤ _ + _ + K/2
  have hd₀ : radiusTime t * reverseBound K y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht'.le
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (mul_nonneg zero_le_two (pos _).le))
  have hd₁ : radiusTime t * reverseBound K t = -K/2 := by
    unfold reverseBound
    field_simp
    ring
  have hx := fee_bound (Y:=Y) (j:=j) hm hl.1 ht.2
  linarith only [hm₀,hx,hd₀,hd₁,mul_le_mul_of_nonneg_left he ht'.le]


end Critical.Tangent.Cubic.Feed
