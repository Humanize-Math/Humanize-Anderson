import Critical.TransitArcGainPeak

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Set
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j : ℕ} {r y A : ℝ}

theorem growth_peak (hi : r ∈ Icc (tick i) (tick (i+1))) (hij : i ≤ j) (hr : r ≤ y)
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u)) :
    ∃ (l : ℕ) (t : ℝ), l ∈ Icc i j ∧ t ∈ Icc (tick l) (tick (l+1)) ∧ t ∈ Icc r y ∧
      Each tick i j r y (fun n u => ‖Y n u‖ / Real.exp u ≤ ‖Y l t‖ / Real.exp t) := by
  obtain ⟨l,t,hl,ht,hv,hp⟩ := gain_peak (1/2) (0:E) hi hij hr hd
  refine ⟨l,t,hl,ht,hv,?_⟩
  intro n hn u hu hw
  have he := hp n hn u hu hw
  have heq (x : ℝ) : amplify (1/2) r x = Real.exp x / Real.exp r := by
    rw [amplify,← Real.exp_sub]
    congr 1
    ring
  rw [sub_zero,sub_zero,heq,heq,div_div_eq_mul_div,div_div_eq_mul_div,
    mul_div_right_comm,mul_div_right_comm _ (Real.exp r)] at he
  exact le_of_mul_le_mul_right he (Real.exp_pos _)

theorem mesh_growth (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : y ∈ Icc (tick j) (tick (j+1)))
    (hij : i ≤ j) (hr : r ≤ y) (ha : 0 ≤ A)
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u))
    (hf : Each tick i j r y (fun n u => ‖F n u‖ ≤
      A*Real.exp u/4 + ‖Y n u‖/4))
    (h₀ : ‖Y i r‖ ≤ A*Real.exp r/4)
    (hs : Each tick i j r y (fun n u => jumps tick Y i n ≤ A*Real.exp u/4)) :
    ‖Y j y‖ ≤ A*Real.exp y := by
  obtain ⟨l,t,hl,ht,hv,hp⟩ := growth_peak hi hij hr hd
  let H := ‖Y l t‖ / Real.exp t
  let D := fun x => (A/4 + H/4)*Real.exp x
  have hD (x : ℝ) : HasDerivAt D (D x) x := (Real.hasDerivAt_exp x).const_mul _
  have he := mesh_price (Y:=Y) (F:=F) hm hi ht hv.1 hl.1 hD
    (fun n hn u hu hu' => by
      have hn' : n ∈ Icc i j := ⟨hn.1,hn.2.trans hl.2⟩
      have hv' : u ∈ Icc r y := ⟨hu'.1,hu'.2.trans hv.2⟩
      refine ⟨hd n hn' u hu hv',(hf n hn' u hu hv').trans ?_⟩
      have hu₀ : ‖Y n u‖ ≤ H*Real.exp u :=
        (div_le_iff₀ (Real.exp_pos _)).mp (hp n hn' u hu hv')
      unfold D
      linarith only [hu₀])
  have ht₀ : H*Real.exp t = ‖Y l t‖ := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hn : 0 ≤ H*Real.exp r := mul_nonneg (div_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le
  have hh : H ≤ A := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos t)
    unfold D at he
    linarith only [h₀,he,hn,ht₀,hs l hl t ht hv,norm_sub_norm_le (Y l t) (Y i r),
      mul_nonneg ha (Real.exp_pos t).le]
  exact (div_le_iff₀ (Real.exp_pos y)).mp
    ((hp j ⟨hij,le_rfl⟩ y hj (right_mem_Icc.mpr hr)).trans hh)

end Critical.Tangent.Cubic.Feed
