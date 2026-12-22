import Critical.TransitArcLegTwins

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology
set_option maxHeartbeats 210000

variable {N ξ C α κ M A d : ℝ}

/-- The rates in the polynomial bound and the crude bound can be much larger
than the loss budget. Only the final spatial exponent depends on these rates. -/
structure TailRates (C α ξ κ : ℝ) : Prop where
  positive : 0 < κ
  cost : 0 ≤ C
  loss : 0 < ξ
  decay : 4*κ ≤ α
  medium : 2*κ*C ≤ α/2
  close : 2*κ*C ≤ α/2*(ξ/64)

theorem tail_rates (hC : 0 ≤ C) (ha : 0 < α) (hx : 0 < ξ) :
    ∃ κ, TailRates C α ξ κ := by
  let r := min (α/4) (min (α/2) (α/2*(ξ/64))/(2*(C+1)))
  have hr : 0 < r := by unfold r; positivity
  have hh : 2*r*C ≤ min (α/2) (α/2*(ξ/64)) := by
    have hu : r * (2*(C+1)) ≤ min (α/2) (α/2*(ξ/64)) :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [hu,hr]
  refine ⟨r,hr,hC,hx,?_,hh.trans (min_le_left _ _),hh.trans (min_le_right _ _)⟩
  have hs : r ≤ α/4 := min_le_left _ _
  linarith

theorem TailRates.absorb (h : TailRates C α ξ κ) (hn : 1 ≤ N) (hm : 0 ≤ M) (hd : 0 ≤ d)
    (hu : A ≤ N^(ξ/64))
    (hf : A ≤ N^C*Real.exp (-α*d)+Real.exp (-M))
    (hc : A ≤ Real.exp (C*M)*Real.exp (-α*d)) :
    A ≤ 2*N^(ξ/32)*Real.exp (-(2*κ)*d) := by
  have hk := h.positive
  have ha : 0 < α := by linarith only [hk,h.decay]
  have hx := h.loss
  have hl := Real.log_nonneg hn
  have hn' := zero_lt_one.trans_le hn
  rw [Real.rpow_def_of_pos hn'] at hu
  rw [Real.rpow_def_of_pos hn',← Real.exp_add] at hf
  rw [← Real.exp_add] at hc
  rw [Real.rpow_def_of_pos hn',mul_assoc,← Real.exp_add,two_mul]
  have hl' : 0 ≤ Real.log N * (ξ/32) := by positivity
  by_cases h₁ : α/2*d ≤ C*Real.log N
  · have hb : 2*κ*d ≤ Real.log N*(ξ/64) := by
      apply le_of_mul_le_mul_left _ (half_pos ha)
      linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*κ by positivity),
        mul_le_mul_of_nonneg_right h.close hl]
    refine hu.trans (le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
    linarith only [hb]
  by_cases h₂ : α/2*d ≤ C*M
  · have hb : 2*κ*d ≤ M := by
      apply le_of_mul_le_mul_left _ (half_pos ha)
      linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*κ by positivity),
        mul_le_mul_of_nonneg_right h.medium hm]
    refine hf.trans (add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_))
    · linarith only [mul_le_mul_of_nonneg_right h.decay hd,h₁,hl']
    linarith only [hb,hl']
  refine hc.trans (le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
  linarith only [mul_le_mul_of_nonneg_right h.decay hd,h₂,hl']

end Critical.LinearFlow.Meter
