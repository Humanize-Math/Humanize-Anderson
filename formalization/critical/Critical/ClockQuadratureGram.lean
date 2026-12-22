import Critical.TensorMatrix

/-! A real Gram factor for the anisotropic Gaussian, obtained by elimination. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes Matrix

private theorem factor {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j, G i j = G j i)
    (hp : ∀ x : Fin n → ℝ, (∃ i, x i ≠ 0) →
      0 < ∑ i, ∑ j, G i j * x i * x j) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, G = B.transpose * B := by
  induction n with
  | zero =>
    exact ⟨0, by ext i; exact Fin.elim0 i⟩
  | succ n ih =>
    have h : 0 < G 0 0 := by
      have ha := hp (fun i => if i = 0 then 1 else 0) ⟨0, by simp⟩
      simpa [mul_ite] using ha
    let a (i : Fin n) := G 0 i.succ
    let C : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of (fun i j => G i.succ j.succ - a i * a j / G 0 0)
    have hc (i j) : C i j = C j i := by
      simp only [C, Matrix.of_apply,hs i.succ j.succ,mul_comm (a i) (a j)]
    have hk (x : Fin n → ℝ) (hx : ∃ i, x i ≠ 0) :
        0 < ∑ i, ∑ j, C i j * x i * x j := by
      let z := ∑ i, a i * x i
      let w : Fin (n+1) → ℝ := Fin.cons (-z / G 0 0) x
      obtain ⟨i,hi⟩ := hx
      have hv := hp w ⟨i.succ, by simpa only [w,Fin.cons_succ] using hi⟩
      have h₁ : ∑ j, G 0 j.succ * (-z / G 0 0) * x j = (-z / G 0 0) * z := by
        conv_rhs => rhs; unfold z
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by unfold a; ring
      have h₂ : ∑ i, G i.succ 0 * x i * (-z / G 0 0) = z * (-z / G 0 0) := by
        rw [← Finset.sum_mul]
        simp only [fun (i : Fin n) => hs i.succ 0,z,a]
      have h₃ : (∑ i, ∑ j, a i * a j / G 0 0 * x i * x j) = z*z/G 0 0 := by
        unfold z
        rw [Finset.sum_mul,Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum,Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [Fin.sum_univ_succ,w,Fin.cons_zero,Fin.cons_succ,
        Finset.sum_add_distrib,h₁,h₂] at hv
      simp only [C,Matrix.of_apply,sub_mul,Finset.sum_sub_distrib,h₃]
      apply lt_of_lt_of_eq hv
      field_simp
      ring
    obtain ⟨D,hD⟩ := ih C hc hk
    let u : Fin (n+1) → ℝ := Fin.cons (Real.sqrt (G 0 0)) (fun i => a i / Real.sqrt (G 0 0))
    let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
      Matrix.of (Fin.cons u fun i => Fin.cons 0 (D i))
    have ht := Real.sqrt_pos.mpr h
    refine ⟨B, ?_⟩
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [B,u,Real.mul_self_sqrt h.le]
    · simp [B,u,a,mul_div_cancel₀ _ ht.ne']
    · simp [B,u,a,ht.ne',hs _ 0]
    · rename_i i j
      have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hD
      simp only [C,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply] at he
      simp only [B,u,Matrix.of_apply,Matrix.transpose_apply,Fin.cons_zero,Fin.cons_succ,
        ← he,div_mul_div_comm,Real.mul_self_sqrt h.le]
      ring

theorem gram {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) :
    ∃ B : KineticMatrix, G = B.transpose * B := by
  apply factor G hs
  rintro x ⟨i,hi⟩
  have ha : 0 < squareSum x := Finset.sum_pos' (fun k _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  exact lt_of_lt_of_le (half_pos ha) (hG.elliptic x).1

end Critical.TwoLoop.Quadrature

