import Critical.TransitArcScalarRise

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open Set Origin
set_option maxHeartbeats 320000

variable {N r t y d C K : ℝ} {tick : ℕ → ℝ} {i j : ℕ} {Y B : ℕ → ℝ → ℝ}

structure Interval (tick : ℕ → ℝ) (i j : ℕ) (r y N : ℝ) : Prop where
  mono : Monotone tick
  left : r ∈ Icc (tick i) (tick (i+1))
  right : y ∈ Icc (tick j) (tick (j+1))
  order : i ≤ j
  length : -3*N ≤ r
  late : y ≤ 0
  wide : Wide N
  count : ((Finset.Ico i j).card:ℝ) ≤ N^2/8

theorem Interval.charge (h : Interval tick i j r y N) {n : ℕ} (hn : n ∈ Icc i j) :
    ((n:ℝ)-i)*(1/N^3) ≤ 1/root N^2 := by
  have hc : (n:ℝ)-i ≤ N^2/8 := by
    have hh := h.count
    rw [Nat.card_Ico,Nat.cast_sub h.order] at hh
    exact (sub_le_sub_right (Nat.cast_le.mpr hn.2) _).trans hh
  exact total h.wide hc

theorem Interval.accumulate (h : Interval tick i j r y N)
    (hf : Each tick i j r y (fun n u => ∃ v, HasDerivAt (Y n) v u ∧
      -(N*residual N r u) ≤ v+C))
    (hj : ∀ n ∈ Ico i j, Y n (tick (n+1)) ≤ Y (n+1) (tick (n+1)) + 1/N^3) :
    Each tick i j r y (fun n u => Y i r ≤ Y n u + C*(u-r) + 5/root N^2) := by
  let Z := fun n u => Y n u + C*(u-r) + reserve N r u
  have hp := zero_lt_one.trans_le h.wide.1
  have ht : 1 ≤ root N := by linarith only [h.wide.2.1]
  have h₀ := zero_lt_one.trans_le ht
  intro n hn u hu hv
  have hZ : Each tick i n r u (fun l => Rising (Z l)) := by
    intro l hl z hz hz'
    obtain ⟨v,hv',hb⟩ := hf l ⟨hl.1,hl.2.trans hn.2⟩ z hz ⟨hz'.1,hz'.2.trans hv.2⟩
    refine ⟨_,(hv'.add (((hasDerivAt_id' z).sub_const r).const_mul C)).add
      (reserve_deriv hp r z),?_⟩
    linarith only [hb]
  have hJ : ∀ l ∈ Ico i n, Z l (tick (l+1)) ≤ Z (l+1) (tick (l+1)) + 1/N^3 := by
    intro l hl
    unfold Z
    linarith only [hj l ⟨hl.1,hl.2.trans_le hn.2⟩]
  have hh := mesh_rise h.mono h.left hu hv.1 hn.1 hZ hJ
  unfold Z at hh
  rw [reserve_zero,sub_self,mul_zero] at hh
  have hl := (reserve_end h.wide h.length (hv.2.trans h.late)).trans
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h₀)
      (pow_le_pow_right₀ ht (by decide)))
  have ht' := h.charge hn
  simp only [div_eq_mul_inv] at hl ht' hh ⊢
  linarith only [hl,ht',hh]

end Critical.Tangent.Cubic.Feed.Scalar
