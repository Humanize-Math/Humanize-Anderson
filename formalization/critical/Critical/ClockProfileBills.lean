import Critical.ClockProfileFrame

/-! The endpoint cost only needs a sublinear bound on the unnormalised shift. -/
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



theorem power_fees {c : ℝ} (hc : Profile.Control i D N K) (hD : 8 ≤ D)
    (ht : δ ≤ 1/2) (hk : (n:ℝ) ≤ D*N) (hl : 1 ≤ c) (he : N = c^16) :
    (D*N)^2*(n*(1/N^4)) + D*N*(2*(428*(2/c^12)^2)+n*(1/N^4)) ≤
      4*i*(K*N^(-δ)) := by
  have hd := zero_lt_one.trans_le hc.unit
  have hi := hc.positive
  have hn := zero_lt_one.trans_le hl
  have hh : 1 ≤ N := he.symm ▸ one_le_pow₀ hl
  have hK := hd.trans_le hc.limit
  have h₂ : (1:ℝ)/c^8 ≤ N^(-δ) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hh (neg_le_neg ht))
    rw [he,← Real.rpow_natCast_mul hn.le,show (↑(16:ℕ):ℝ)*(-(1/2)) = -↑(8:ℕ) by norm_num,
      Real.rpow_neg hn.le,Real.rpow_natCast,one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hK.le)
    (show 0 ≤ 4*i by positivity))
  subst N
  calc
    _ ≤ (D*c^16)^2*(D*c^16*(1/(c^16)^4)) +
        D*c^16*(2*(428*(2/c^12)^2)+D*c^16*(1/(c^16)^4)) := by gcongr
    _ = D^3/c^16 + (3424*D)/c^8 + D^2/c^32 := by field_simp; ring
    _ ≤ D^3/c^8 + (3424*D)/c^8 + D^2/c^8 := by gcongr <;> first | assumption | norm_num
    _ = (D^3+3424*D+D^2)/c^8 := by ring
    _ ≤ (4*i*K)/c^8 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hc.second,pow_nonneg hd.le 3,sq_nonneg D,hd,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hD 2) hd.le]
    _ = _ := by ring

theorem bills {c : ℝ} (hc : Profile.Control i D N K) (hD : 8 ≤ D)
    (ht : δ ≤ 1/2) (hl : 1 ≤ c) (heq : N = c^16) (hn : 0 < n) (hk : (n:ℝ) ≤ D*N)
    (he : ∀ j, (j = 0 ∨ n ≤ j) → endsFee r G n index time j ≤ 428*(2/c^12)^2)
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
    (mul_pos hd hN).le j)).trans (le_trans ?_ (power_fees hc hD ht hk hl heq))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,endsFee_sum r G index time hn]
  gcongr

end Critical.TwoLoop.Physical
