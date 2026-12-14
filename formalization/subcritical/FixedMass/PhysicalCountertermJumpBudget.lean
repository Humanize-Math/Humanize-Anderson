import FixedMass.PhysicalCountertermJumpShooting

/-! The genuine physical insertion bounds sum to a quantity smaller
than any fixed positive multiple of (g^2). -/

open Filter Function Set
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

theorem eventually_physicalCountertermJump_budget {strength B d K A H : ℝ} {n : ℝ → ℕ}
    (hstrength : 0 < strength) (hB : 0 < B) (hd : 0 < d) (hK : 0 ≤ K) (hH : 0 < H)
    (hn : ∀ᶠ L in atTop, ((n L : ℕ) : ℝ) ≤ A*L) :
    ∀ᶠ L in atTop,
      let D := K*(((2*(1+2*B))^4*L^2)*Real.exp (-(d*L))+Real.exp (-((B/8)^4*L^2)))
      0 ≤ D ∧ ((2*n L+1 : ℕ):ℝ)*D < H*(strength/Real.sqrt L)^2 := by
  let D (L : ℝ) := K*(((2*(1+2*B))^4*L^2)*Real.exp (-(d*L))+Real.exp (-((B/8)^4*L^2)))
  let N (L : ℝ) := 2*n L+1
  let C := K*max ((2*(1+2*B))^4) 1
  have hD (L : ℝ) : 0 ≤ D L := by dsimp only [D]; positivity
  have hN : ∀ᶠ L in atTop, ((N L : ℕ) : ℝ) ≤ (2*A+1)*L := by
    filter_upwards [hn,eventually_ge_atTop (1 : ℝ)] with L hL hL1
    dsimp only [N]
    push_cast
    linarith only [hL,hL1,show (2*A+1)*L = 2*(A*L)+L by ring]
  have hC : 0 ≤ C := mul_nonneg hK (zero_le_one.trans (le_max_right _ _))
  have hT := tendsto_normalized_jump_variation (n := N) (c := (B/8)^4) (C := C) (B := 2*A+1)
    (gamma := d) (strength := strength) (rate := fun _ _ ↦ d) (variation := fun L _ ↦ D L)
    (pow_pos (div_pos hB (by norm_num)) 4) hd hstrength hC hN
    (Eventually.of_forall fun _ _ _ ↦ le_rfl) ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ),hT.eventually (Iio_mem_nhds hH)] with L hL hLt
    refine ⟨hD L,?_⟩
    change (∑ i ∈ Finset.range (N L), |D L|)/(strength/Real.sqrt L)^2 < H at hLt
    rw [abs_of_nonneg (hD L),Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hLt
    exact (div_lt_iff₀ (sq_pos_of_pos (div_pos hstrength (Real.sqrt_pos.2 (zero_lt_one.trans_le hL))))).1 hLt
  · refine Eventually.of_forall fun L i _ ↦ ?_
    rw [abs_of_nonneg (hD L)]
    let a := (2*(1+2*B))^4
    let e := L^2*Real.exp (-(d*L))
    let f := Real.exp (-((B/8)^4*L^2))
    have hKa : K*a ≤ C := mul_le_mul_of_nonneg_left (le_max_left a 1) hK
    have hKC : K ≤ C := (mul_one K).symm.le.trans (mul_le_mul_of_nonneg_left (le_max_right a 1) hK)
    change D L ≤ C*(e+f)
    calc
      D L = (K*a)*e+K*f := by dsimp only [D,a,e,f]; ring
      _ ≤ C*e+C*f :=
        add_le_add (mul_le_mul_of_nonneg_right hKa (by dsimp only [e]; positivity))
          (mul_le_mul_of_nonneg_right hKC (Real.exp_nonneg _))
      _ = _ := (mul_add _ _ _).symm

end FixedMass
