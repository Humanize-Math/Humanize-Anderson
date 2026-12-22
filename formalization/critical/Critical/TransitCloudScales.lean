import Critical.SeedMesh

noncomputable section
namespace Critical.Seed.Mesh
set_option maxHeartbeats 420000
variable {β N τ : ℝ} {s : Setup β} (r : Mesh s N τ)
    {j k : ℕ} {a L t : ℝ}

private theorem first_after (hj : j < r.k) (ha : r.t 0 ≤ a) (hb : a ≤ r.t (j+1)) :
    ∃ i ≤ j, a ≤ r.t (i+1) ∧ r.t (i+1) ≤ 2*a := by
  have he : ∃ i : ℕ, a ≤ r.t (i+1) := ⟨j,hb⟩
  let i := Nat.find he
  have hi : i ≤ j := Nat.find_min' he hb
  have ht : r.t i ≤ a := by
    rcases Nat.eq_zero_or_pos i with hz|hz
    · rwa [hz]
    · have h₀ : ¬ a ≤ r.t (i-1+1) := Nat.find_min he (Nat.sub_lt hz Nat.one_pos)
      rw [Nat.sub_add_cancel hz] at h₀
      exact le_of_not_ge h₀
  refine ⟨i,hi,Nat.find_spec he,(r.step i (hi.trans_lt hj)).2.trans ?_⟩
  exact mul_le_mul (by linarith only [s.small,s.step]) ht (r.pos _).le (by norm_num)

/-- A list of at most k exclusions can be avoided by k+1 deterministic
choices. The candidate times differ by at least the square of the mesh length. -/
theorem scale_choices {d : ℕ} (hj : j < r.k) (hL : 2 ≤ L)
    (ht : L^(d+2+2*k) * r.t 0 ≤ r.t (j+1)) :
    ∃ pick : Fin (k+1) → ℕ,
      (∀ m, pick m < j ∧ L^d*r.t (pick m+1) ≤ r.t (j+1) ∧
        r.t (j+1) ≤ L^(d+2+2*k)*r.t (pick m+1)) ∧
      ∀ m n, m < n → L^2*r.t (pick n+1) ≤ 16*r.t (pick m+1) := by
  have h₁ : 1 ≤ L := by linarith only [hL]
  have hpos := zero_lt_one.trans_le h₁
  let t := r.t (j+1)
  have ht' : 0 < t := r.pos _
  have h₂ : 4 ≤ L^2 := by nlinarith only [hL]
  let e (m : Fin (k+1)) := d+2+2*m.val
  let a m := t / L^(e m)
  have h₃ (m) : e m ≤ d+2+2*k := by unfold e; omega
  have h₄ (m) : L^d*4 ≤ L^(e m) := by
    unfold e
    rw [pow_add,pow_add L d 2]
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁))
  have ha (m) : r.t 0 ≤ a m := by
    apply (le_div_iff₀' (by positivity : 0 < L^(e m))).mpr
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (h₃ m)) (r.pos _).le).trans ht
  have hb (m) : a m ≤ r.t (j+1) := div_le_self ht'.le (one_le_pow₀ h₁)
  choose pick hp hlow hhigh using fun m => r.first_after hj (ha m) (hb m)
  refine ⟨pick,?_,?_⟩
  · intro m
    have hh : L^d * r.t (pick m+1) < t := by
      refine (mul_le_mul_of_nonneg_left (hhigh m) (by positivity : 0 ≤ L^d)).trans_lt ?_
      unfold a
      rw [← mul_assoc,← mul_div_assoc,div_lt_iff₀' (by positivity)]
      exact mul_lt_mul_of_pos_right (lt_of_lt_of_le
        (mul_lt_mul_of_pos_left (by norm_num : (2:ℝ) < 4) (by positivity)) (h₄ m)) ht'
    refine ⟨lt_of_le_of_ne (hp m) ?_,hh.le,?_⟩
    · intro he
      rw [he] at hh
      exact (not_le.mpr hh) (le_mul_of_one_le_left ht'.le (one_le_pow₀ h₁))
    · exact ((div_le_iff₀' (by positivity : 0 < L^(e m))).mp (hlow m)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (h₃ m)) (r.pos _).le)
  · intro m n hmn
    have he : e m+2 ≤ e n := by unfold e; omega
    have hh : L^2*a n ≤ a m := by
      unfold a
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ he) ht'.le)
      rw [pow_add]
      ring
    exact (mul_le_mul_of_nonneg_left (hhigh n) (sq_nonneg L)).trans
      (by linarith only [hh,hlow m,r.pos (pick m+1)])

end Critical.Seed.Mesh
