import Critical.AnnulusFreeSamples

/-! The derivative of an annular displacement tested on local rows.
The Gaussian and primitive terms are transposed in the second sum.
The support of the derivative is expressed on actual directions. -/
noncomputable section
namespace Critical.Tangent.FreeSum

variable {E Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] {n L : ℕ} [NeZero n] {d₀ : ℝ} {a : α → Cell n}
    (hm : 4*L ≤ n) (Y Z : Cell n → Ω → ℝ)
    (h : Cell n → E) (P : Cell n → Ω → E)
    (D : Cell n → Ω → E →L[ℝ] ℝ)

def whirl (d₀ : ℝ) (z : Ω) :=
  d₀⁻¹ • ∑ i, ∑ j, p hm i j • (Z j z • P i z - Y i z • h j)

def reads (f : Cell n → ℝ) (d₀ : ℝ) (z : Ω) :=
  ∑ k, f k * (Y k z + D k z (whirl hm Y Z h P d₀ z))

theorem image_sum (ha : Function.Injective a) (i : Cell n)
    (f : Cell n → ℝ) (hh : ∀ k, k-i ∉ Set.range a → f k = 0) :
    (∑ k, f k) = ∑ t, f (i+a t) := by
  classical
  let e (t : α) := i+a t
  have he : Function.Injective e := fun _ _ h => ha (add_left_cancel h)
  rw [← Finset.sum_image (f:=f) he.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ h
  apply hh
  rintro ⟨t,ht⟩
  apply h
  exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,by dsimp only [e]; rw [ht]; abel⟩

theorem coefficients (ha : Function.Injective a) (f : Cell n → ℝ)
    (C : α → Cell n → Ω → ℝ) (d : α → ℝ) (A : Cell n → Ω → E)
    (z : Ω) (hl : ∀ k j, k-j ∉ Set.range a → D k z (A j z) = 0)
    (he : ∀ t j, D (j+a t) z (A j z) = d t + C t j z) :
    (∑ k, f k * ∑ i, ∑ j, p hm i j * (Y i z * D k z (A j z))) =
      ∑ t, term hm (Weight.moved f (a t)) Y (C t) (d t) z := by
  simp only [Finset.mul_sum,term,Weight.moved]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun t i =>
    ∑ j, f (j+a t)*p hm i j*Y i z*(d t+C t j z))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun t j => f (j+a t)*p hm i j*Y i z*(d t+C t j z))]
  apply Finset.sum_congr rfl
  intro j _
  rw [image_sum ha j _ (fun k hk => by rw [hl k j hk]; ring)]
  apply Finset.sum_congr rfl
  intro t _
  rw [he]
  ring

theorem reads_eq (ha : Function.Injective a) (f : Cell n → ℝ)
    (G H : α → Cell n → Ω → ℝ) (d e : α → ℝ) (z : Ω)
    (hl : ∀ k j, k-j ∉ Set.range a → D k z (h j) = 0)
    (hr : ∀ k i, k-i ∉ Set.range a → D k z (P i z) = 0)
    (hd : ∀ t j, D (j+a t) z (h j) = d t + G t j z)
    (he : ∀ t i, D (i+a t) z (P i z) = e t + H t i z) :
    reads hm Y Z h P D f d₀ z = linear Finset.univ f Y z +
      d₀⁻¹ * changes hm (fun t => Weight.moved f (a t)) Y Z G H d e z := by
  rw [changes,Finset.sum_sub_distrib,
    ← coefficients hm Z D ha f H e P z hr he,
    ← coefficients hm Y D ha f G d (fun j _ => h j) z hl hd]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,linear,← Finset.sum_add_distrib,reads]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_add]
  congr 1
  rw [whirl,map_smul,smul_eq_mul,← mul_sub,mul_left_comm]
  congr 2
  simp only [map_sum,map_smul,map_sub,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [p_comm]

end Critical.Tangent.FreeSum
