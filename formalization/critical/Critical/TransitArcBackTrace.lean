import Critical.TransitArcBackToll

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime radius_deriv pos)
open Set Filter Topology
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j l : ℕ} {r t y K A : ℝ}

def Each (tick : ℕ → ℝ) (i j : ℕ) (r y : ℝ) (p : ℕ → ℝ → Prop) :=
  ∀ n ∈ Icc i j, ∀ u ∈ Icc (tick n) (tick (n+1)), u ∈ Icc r y → p n u

theorem reverse_estimate (hm : Monotone tick)
    (hj : y ∈ Icc (tick j) (tick (j+1))) (hk : 0 ≤ K)
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u))
    (hf : Each tick i j r y (fun n u => ‖F n u‖ ≤ K/radiusTime u)) :
    Each tick i j r y (fun n u => radiusTime u*‖Y n u‖ ≤
      radiusTime y*‖Y j y‖ + fees tick Y i j + K/2) := by
  intro l hl t ht hs
  have he := mesh_price (Y:=Y) (F:=F) hm ht hj hs.2 hl.2 (reverse_deriv K)
    (fun n hn u hu hv => by
      have hn' : n ∈ Icc i j := ⟨hl.1.trans hn.1,hn.2⟩
      have hv' : u ∈ Icc r y := ⟨hs.1.trans hv.1,hv.2⟩
      exact ⟨hd n hn' u hu hv',hf n hn' u hu hv'⟩)
  have ht' := pos t
  have hm₀ : radiusTime t*‖Y l t‖ ≤ radiusTime t*‖Y j y - Y l t‖ + radiusTime y*‖Y j y‖ := by
    have hu := norm_add_le (Y l t - Y j y) (Y j y)
    rw [sub_add_cancel,norm_sub_rev] at hu
    refine (mul_le_mul_of_nonneg_left hu ht'.le).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (radius_increases hs.2) (norm_nonneg _))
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
