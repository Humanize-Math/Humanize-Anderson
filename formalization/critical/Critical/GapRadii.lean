import Critical.GapEvolution

/-!
# Earlier heat time in Lemma T:gap

Scan a finite prefix backwards. If a level with sufficiently short
heat time exists, the first one encountered has time within a factor
of two of the threshold. Otherwise the kinetic bound at the initial
level suffices. The last, possibly partial step obeys the same argument.
-/
noncomputable section
namespace Critical.Screen.Radii
open Filter Topology

variable {t : ℕ → ℝ} {i : ℕ} {δ L A σ : ℝ}

private theorem backward {T : ℝ} (h : T ≤ 20*t (i+1))
    (hstep : ∀ j ≤ i, t (j+1) ≤ 2*t j) :
    (∃ k ≤ i, 20*t k ≤ T ∧ T ≤ 40*t k) ∨ T ≤ 20*t 0 := by
  induction i with
  | zero =>
    rcases le_total T (20*t 0) with h₀ | h₀
    · exact Or.inr h₀
    · exact Or.inl ⟨0,le_rfl,h₀,by linarith only [h,hstep 0 le_rfl]⟩
  | succ i ih =>
    rcases le_total T (20*t (i+1)) with h₀ | h₀
    · rcases ih h₀ (fun j hj => hstep j (Nat.le_succ_of_le hj)) with ⟨k,hk,h₁,h₂⟩ | he
      · exact Or.inl ⟨k,Nat.le_succ_of_le hk,h₁,h₂⟩
      · exact Or.inr he
    · exact Or.inl ⟨i+1,le_rfl,h₀,by linarith only [h,hstep (i+1) le_rfl]⟩

/-- No lower bound on the step size or monotonicity of the preceding
sequence is needed for the search. -/
theorem scan (ht : 0 < t (i+1)) (hstep : ∀ j ≤ i, t (j+1) ≤ 2*t j) :
    (∃ k ≤ i, 20*t k ≤ t (i+1) ∧ t (i+1) ≤ 40*t k) ∨ t (i+1) ≤ 20*t 0 :=
  backward (by linarith only [ht]) hstep

/-- The two alternatives required by `Evolution.earlier`. -/
theorem earlier (ht : 0 < t (i+1)) (hstep : ∀ j ≤ i, t (j+1) ≤ 2*t j)
    (hd : 0 < δ) (hL : 0 ≤ L) (hA : L*t 0 ≤ A) (hs : 0 ≤ σ)
    (h₁ : 5120*σ ≤ δ*t (i+1)) (h₂ : 8*σ*(5*δ+40*A) ≤ t (i+1)) :
    (∃ k ≤ i, 20*t k ≤ t (i+1) ∧ 128*σ ≤ δ*t k) ∨
      8*σ*(5*δ/t (i+1)+L) ≤ 1 := by
  rcases scan ht hstep with ⟨k,hk,hsep,hk'⟩ | he
  · exact Or.inl ⟨k,hk,hsep,by linarith only [h₁,mul_le_mul_of_nonneg_left hk' hd.le]⟩
  right
  have h₀ : 0 < t 0 := by linarith only [he,ht]
  have hb : L*t (i+1) ≤ 40*A := by
    linarith only [mul_le_mul_of_nonneg_left he hL,hA,mul_nonneg hL h₀.le]
  apply le_of_mul_le_mul_right _ ht
  rw [one_mul,mul_assoc,add_mul,div_mul_cancel₀ _ ht.ne']
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by positivity)).trans h₂

/-- Explicit conditions at a smoothing length at most w/n. Both
inequalities depend only on the gap and the initial kinetic constant. -/
theorem earlier_sq {n : ℝ} (ht : 0 < t (i+1)) (hstep : ∀ j ≤ i, t (j+1) ≤ 2*t j)
    (hd : 0 < δ) (hL : 0 ≤ L) (hA : L*t 0 ≤ A) (hs : 0 ≤ σ)
    (hn : 0 < n) (h₁ : 5120 ≤ δ*n^2) (h₂ : 8*(5*δ+40*A) ≤ n^2)
    (hσ : σ ≤ t (i+1)/n^2) :
    (∃ k ≤ i, 20*t k ≤ t (i+1) ∧ 128*σ ≤ δ*t k) ∨
      8*σ*(5*δ/t (i+1)+L) ≤ 1 := by
  have he := (le_div_iff₀ (sq_pos_of_pos hn)).mp hσ
  refine earlier ht hstep hd hL hA hs ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right h₁ hs,mul_le_mul_of_nonneg_left he hd.le]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hs,he]

/-- The same threshold works throughout an arbitrary finite prefix. -/
theorem eventually (hd : 0 < δ) (A : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ {t : ℕ → ℝ} {i : ℕ} {L σ : ℝ},
      0 < t (i+1) → (∀ j ≤ i, t (j+1) ≤ 2*t j) → 0 ≤ L → L*t 0 ≤ A →
      0 ≤ σ → σ ≤ t (i+1)/n^2 →
      (∃ k ≤ i, 20*t k ≤ t (i+1) ∧ 128*σ ≤ δ*t k) ∨
        8*σ*(5*δ/t (i+1)+L) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (5120/δ),
    eventually_ge_atTop (8*(5*δ+40*A))] with n hn h₁ h₂
  have hsq : n ≤ n^2 := by nlinarith only [hn]
  have hm := (div_le_iff₀ hd).mp (h₁.trans hsq)
  rw [mul_comm] at hm
  intro t i L σ ht hstep hL hA hs hσ
  exact earlier_sq ht hstep hd hL hA hs (zero_lt_one.trans_le hn) hm (h₂.trans hsq) hσ

theorem eventually_nat (hd : 0 < δ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {t : ℕ → ℝ} {i : ℕ} {L σ : ℝ},
      0 < t (i+1) → (∀ j ≤ i, t (j+1) ≤ 2*t j) → 0 ≤ L → L*t 0 ≤ A →
      0 ≤ σ → σ ≤ t (i+1)/(n:ℝ)^2 →
      (∃ k ≤ i, 20*t k ≤ t (i+1) ∧ 128*σ ≤ δ*t k) ∨
        8*σ*(5*δ/t (i+1)+L) ≤ 1 :=
  tendsto_natCast_atTop_atTop.eventually (eventually hd A)

end Critical.Screen.Radii
