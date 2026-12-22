import Critical.TransitArcGainPeak

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime radius_deriv pos)
open Set Filter Topology
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j l : ℕ} {r t y K A : ℝ}


variable {U W : ℕ → ℝ → E} {D G : ℝ → ℝ} {L : E} {ε : ℝ}

theorem gain_estimate (hm : Monotone tick) (hk : 0 ≤ K)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : y ∈ Icc (tick j) (tick (j+1)))
    (hij : i ≤ j) (hr : r ≤ y) (hd : ∀ u, HasDerivAt D (G u) u)
    (hf : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u ∧
      HasDerivAt (U n) (W n u) u ∧ ‖F n u - W n u‖ ≤ G u + K*‖Y n u - L‖ ∧ ‖U n u‖ ≤ A))
    (hY : jumps tick Y i j ≤ A) (hU : jumps tick U i j ≤ A)
    (hc : ‖Y i r-L‖ ≤ ε) (hb : ∀ u ∈ Icc r y, D u - D r + 4*A ≤ ε) :
    ‖Y j y - L‖ ≤ 4*ε*amplify K r y := by
  obtain ⟨l,t,hl,ht,hv,hp⟩ := gain_peak (Y:=Y) (F:=F) K L hi hij hr
    (fun n hn u hu hv => (hf n hn u hu hv).1)
  let H := ‖Y l t - L‖ / amplify K r t
  have ha := amplify_pos K r t
  have hh : 0 ≤ H := div_nonneg (norm_nonneg _) ha.le
  have he := mesh_subtract (Y:=Y) (F:=F) (U:=U) (W:=W)
    hm hi ht hv.1 hl.1 (amplify_deriv hd K r H) (fun n hn u hu hs => by
      have hn' : n ∈ Icc i j := ⟨hn.1,hn.2.trans hl.2⟩
      have hs' : u ∈ Icc r y := ⟨hs.1,hs.2.trans hv.2⟩
      obtain ⟨h₁,h₂,h₃,_⟩ := hf n hn' u hu hs'
      exact ⟨h₁,h₂,h₃.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (amplify_pos _ _ _)).mp (hp n hn' u hu hs')) hk))⟩)
  have he' : ‖Y l t - L‖ ≤ 4*ε := by
    have hu := (hf l hl t ht hv).2.2.2
    have hu' := (hf i ⟨le_rfl,hij⟩ r hi (left_mem_Icc.mpr hr)).2.2.2
    have hw : H/2*amplify K r t = ‖Y l t - L‖/2 := by
      rw [div_mul_eq_mul_div,show H*amplify K r t = ‖Y l t - L‖ from div_mul_cancel₀ _ ha.ne']
    have hw' : 0 ≤ H/2*amplify K r r :=
      mul_nonneg (div_nonneg hh zero_le_two) (amplify_pos _ _ _).le
    linarith only [norm_sub_le_norm_sub_add_norm_sub (Y l t) (Y i r) L,hc,
      he,hw,hw',hu,hu',hb t hv,(jumps_prefix tick Y i hl.2).trans hY,
      (jumps_prefix tick U i hl.2).trans hU]
  apply (div_le_iff₀ (amplify_pos _ _ _)).mp
  exact (hp j ⟨hij,le_rfl⟩ y hj (right_mem_Icc.mpr hr)).trans
    ((div_le_self (norm_nonneg _) (Real.one_le_exp_iff.mpr
      (mul_nonneg (mul_nonneg zero_le_two hk) (sub_nonneg.mpr hv.1)))).trans he')

end Critical.Tangent.Cubic.Feed
