import PaperAlignment.EarlierActive

/-! A recursive estimate in the number of active levels, independent of the total mesh size. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
set_option maxHeartbeats 850000
variable {I : Finset ℕ} {n : ℕ} {r U B C R : ℝ} {a : ℕ → ℝ → ℝ}

theorem earlier_probe_iteration (hi : I.card ≤ n)
    (hr : 0 < r) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep : ∀ j ∈ I, ∀ R, r ≤ R → 1200*R ≤ U →
      a j R ≤ C*(B+∑ k ∈ I ∩ Finset.range j, a k (1200*R)))
    (hR : r ≤ R) (hu : 1200^n*R ≤ U) :
    B + ∑ j ∈ I, a j R ≤ (1+n*C)^n*B := by
  let L := 1+(n:ℝ)*C
  have hL : 0 ≤ L := by unfold L; positivity
  have hL' : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have ih : ∀ m : ℕ, ∀ (J : Finset ℕ), J ⊆ I → J.card ≤ m →
      (∀ j ∈ J, I ∩ Finset.range j ⊆ J) →
      ∀ R, r ≤ R → 1200^m*R ≤ U → B + ∑ j ∈ J, a j R ≤ L^m*B := by
    intro m
    induction m with
    | zero =>
      intro J _ hJ _ R _ _
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ),Finset.sum_empty,pow_zero,one_mul,add_zero]
    | succ m ih =>
      intro J hJ hcard hl R hR hu
      have hR' : 0 < R := hr.trans_le hR
      rw [pow_succ,mul_assoc] at hu
      have hh := (le_mul_of_one_le_left (by positivity : 0 ≤ 1200*R)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1200) (n:=m))).trans hu
      have hstep' (j) (hj : j ∈ J) : a j R ≤ C*(L^m*B) := by
        let K := I ∩ Finset.range j
        have hk : K ⊂ J := ⟨hl j hj,fun h => (Nat.lt_irrefl j)
          (Finset.mem_range.mp (Finset.mem_inter.mp (h hj)).2)⟩
        have hK : K.card ≤ m := Nat.le_of_lt_succ ((Finset.card_lt_card hk).trans_le hcard)
        refine (hstep j (hJ hj) R hR hh).trans (mul_le_mul_of_nonneg_left
          (ih K Finset.inter_subset_left hK ?_ (1200*R) (by linarith only [hR,hR']) hu) hC)
        intro k hk l hl
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hl).1,Finset.mem_range.mpr
          ((Finset.mem_range.mp (Finset.mem_inter.mp hl).2).trans
            (Finset.mem_range.mp (Finset.mem_inter.mp hk).2))⟩
      have hsum := Finset.sum_le_sum hstep'
      rw [Finset.sum_const,nsmul_eq_mul] at hsum
      have hJ' : (J.card:ℝ) ≤ n := by exact_mod_cast (Finset.card_le_card hJ).trans hi
      refine (add_le_add (le_mul_of_one_le_left hB (one_le_pow₀ hL' (n:=m)))
        (hsum.trans (mul_le_mul_of_nonneg_right hJ' (by positivity)))).trans_eq ?_
      rw [pow_succ]
      change _ = _ * (1+(n:ℝ)*C) * B
      ring
  exact ih n I (Finset.Subset.refl I) hi (fun _ _ => Finset.inter_subset_left) R hR hu

end Critical.Shield.Method.Vary.Gauge.Board