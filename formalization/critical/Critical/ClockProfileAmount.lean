import Critical.ClockProfileFees

/-! The endpoint and interface fees require only four small powers per insertion. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



variable {n : ℕ} {index : ℕ → ℕ} {time : ℕ → ℝ}


theorem amount (hc : Profile.Control i D N K) (hu : 1 ≤ C) (hD : C ≤ D)
    (ht : δ ≤ 1) (hk : (n:ℝ) ≤ D*N) :
    (D*N)^2*(n*(1/N^4)) + D*N*(2*(428*(C/9/N)^2)+n*(1/N^4)) ≤
      4*i*(K*N^(-δ)) := by
  have hd := hc.unit
  have hc' := zero_lt_one.trans_le hu
  have hd' := zero_lt_one.trans_le hd
  have hn : 1 ≤ N := by nlinarith only [hd,hc.large]
  have hn' := zero_lt_one.trans_le hn
  have hK := hd'.trans_le hc.limit
  have hi := hc.positive
  have h₁ := mul_le_mul_of_nonneg_right hk (show 0 ≤ 1/N^4 by positivity)
  have h₂ : (1:ℝ)/N ≤ N^(-δ) := by
    simpa only [one_div,Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg ht)
  calc
    _ ≤ (D*N)^2*(D*N*(1/N^4)) + D*N*(2*(428*(D/9/N)^2)+D*N*(1/N^4)) := by
      gcongr
    _ = D^3/N + (856/81)*D^3/N + D^2/N^2 := by field_simp; ring
    _ ≤ 4*i*K*(1/N) := by
      have hh : D^2/N^2 ≤ D^2/N := by
        gcongr
        nlinarith only [hn]
      refine (add_le_add le_rfl hh).trans ?_
      rw [← add_div,← add_div,← div_eq_mul_one_div]
      apply div_le_div_of_nonneg_right _ hn'.le
      linarith only [hc.second,pow_nonneg hd'.le 3,sq_nonneg D,hd']
    _ ≤ _ := by
      rw [mul_assoc (4*i)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hK.le) (by positivity)

theorem fees (hc : Profile.Control i D N K) (hu : 1 ≤ C) (hD : C ≤ D)
    (ht : δ ≤ 1) (hn : 0 < n) (hk : (n:ℝ) ≤ D*N)
    (he : ∀ j, (j = 0 ∨ n ≤ j) → endsFee r G n index time j ≤ 428*(C/9/N)^2)
    (hb : ∀ j < n, bJump r G index time j ≤ 1/N^4)
    (hz : ∀ j < n, tJump r G index time j ≤ 1/N^4) :
    (∑ j ∈ Finset.range n, bill r G n index time i D N j) ≤ K*N^(-δ) := by
  have hi := hc.positive
  have hd := zero_lt_one.trans_le hc.unit
  have hN := (show (0:ℝ) < 4*D^2 by positivity).trans_le hc.large
  have he' := add_le_add (he 0 (Or.inl rfl)) (he n (Or.inr le_rfl))
  rw [← two_mul] at he'
  have h₁ : (∑ j ∈ Finset.range n, bJump r G index time j) ≤ n*(1/N^4) := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range n) (fun j hj => hb j (Finset.mem_range.mp hj))
  have h₂ : (∑ j ∈ Finset.range n, tJump r G index time j) ≤ n*(1/N^4) := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range n) (fun j hj => hz j (Finset.mem_range.mp hj))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*i by positivity)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _ => bill_item r G n index time hi
    (mul_pos hd hN).le j)).trans (le_trans ?_ (amount hc hu hD ht hk))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,endsFee_sum r G index time hn]
  gcongr

end Critical.TwoLoop.Physical
