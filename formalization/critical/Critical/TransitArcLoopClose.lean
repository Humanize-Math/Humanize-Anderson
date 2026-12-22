import Critical.TransitArcLoopDrift
import Critical.TransitArcLoopIntegrate

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Set
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j : ℕ} {r y A : ℝ} {M G : ℕ → ℝ → ℝ}


open Origin
variable {N σ δ : ℝ}

theorem integrate_trace (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : y ∈ Icc (tick j) (tick (j+1)))
    (hij : i ≤ j) (hr : r ≤ y) (hn : Wide N) (hs : 0 ≤ σ) (hd : δ < 1/200)
    (hr₀ : -3*N ≤ r) (hy : y ≤ 0) (h₀ : ‖Y i r‖ ≤ 2*σ)
    (hf : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u ∧
      HasDerivAt (M n) (G n u) u ∧ |M n u| ≤ 1/Origin.root N^2 ∧
      ‖F n u - G n u • Y n u‖ ≤ driftRate N (σ + ‖Y n u‖) r u))
    (hY : jumps tick Y i j ≤ driftScale N σ)
    (hM : ∀ T : E, jumps tick (fun n u => M n u • T) i j ≤ driftScale N ‖T‖) :
    ‖Y j y - Y i r‖ ≤ N^(-(2*δ))*σ/64 := by
  obtain ⟨l,t,hl,ht,hv,hp⟩ := gain_peak (Y:=Y) (F:=F) 0 (0:E) hi hij hr
    (fun n hn u hu hv => (hf n hn u hu hv).1)
  simp only [Each,amplify,sub_zero,mul_zero,zero_mul,Real.exp_zero,div_one] at hp
  let T := Y l t
  have hx : 0 ≤ 1/Origin.root N^2 := by positivity
  have ha : 1/Origin.root N^2 ≤ 1 := hn.small_drift.trans (by norm_num)
  have he (k : ℕ) (hk : k ∈ Icc i j) (z : ℝ) (hz : z ∈ Icc (tick k) (tick (k+1)))
      (hu : z ∈ Icc r y) :
      ‖Y k z - Y i r‖ ≤ 21*(1/Origin.root N^2)*(σ+‖T‖) := by
    have h := integrate (Y:=Y) (T:=T) (F:=F) (M:=M) (G:=G)
      hm hi hz hk.1 hu.1 (drift_deriv N (σ+‖T‖) r) ha
      (fun n h₁ u h₂ h₃ => by
        have hn' : n ∈ Icc i j := ⟨h₁.1,h₁.2.trans hk.2⟩
        have hu' : u ∈ Icc r y := ⟨h₃.1,h₃.2.trans hu.2⟩
        exact ⟨(hf n hn' u h₂ hu').2.2.1,hp n hn' u h₂ hu'⟩)
      (fun n h₁ u h₂ h₃ => by
        have hn' : n ∈ Icc i j := ⟨h₁.1,h₁.2.trans hk.2⟩
        have hu' : u ∈ Icc r y := ⟨h₃.1,h₃.2.trans hu.2⟩
        obtain ⟨h₄,h₅,_,h₆⟩ := hf n hn' u h₂ hu'
        refine ⟨h₄,h₅,h₆.trans ?_⟩
        have hh := zero_lt_one.trans_le hn.1
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (add_le_add le_rfl (hp n hn' u h₂ hu')) (sq_nonneg _))
            (by positivity : 0 ≤ 1/N + Real.exp (r-u)))
    refine h.trans (le_trans ?_ (drift_combine hn hs (norm_nonneg T) hr₀ (hu.2.trans hy)))
    exact add_le_add (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left ((jumps_prefix _ _ _ hk.2).trans hY) (by norm_num))
      (mul_le_mul_of_nonneg_left ((jumps_prefix _ _ _ hk.2).trans (hM T)) (by norm_num)))) le_rfl
  have hb : ‖T‖ ≤ 4*σ := by
    have hu := mul_le_mul_of_nonneg_right hn.small_drift (add_nonneg hs (norm_nonneg T))
    change ‖Y l t‖ ≤ 4*σ
    unfold T at hu
    have hh := he l hl t ht hv
    unfold T at hh
    simp only [div_eq_mul_inv] at hu hh
    linarith only [hu,h₀,hh,norm_sub_norm_le (Y l t) (Y i r),hs]
  exact (he j ⟨hij,le_rfl⟩ y hj (right_mem_Icc.mpr hr)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (mul_nonneg (by norm_num) hx)).trans
      (drift_limit hn hs hd))

end Critical.Tangent.Cubic.Feed
