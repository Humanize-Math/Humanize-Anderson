import Critical.TangentFlatGrid

/-! Quantitative form of the triangular estimate in T:crude.
Normalizing by the square of each radius keeps the contribution of the
earlier motions additive. The exponent in the final bound is explicit. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
set_option maxHeartbeats 470000

variable {N A β θ c U T : ℝ} {D r : ℕ → ℝ} {J i : ℕ}

/-- The sum is over the strict past, including the first inserted motion. -/
def Triangular (D r : ℕ → ℝ) (J : ℕ) (T c : ℝ) : Prop :=
  ∀ i ≤ J, D i ≤ (r i)^2*T + c * ∑ j ∈ Finset.range i, (r i / r j)^2 * D j

theorem Triangular.bound (h : Triangular D r J T c) (hc : 0 ≤ c)
    (hr : ∀ i ≤ J, 0 < r i) (hi : i ≤ J) :
    D i ≤ (r i)^2*((1+c)^i*T) := by
  let S := fun k => T + c * ∑ j ∈ Finset.range k, D j / (r j)^2
  have one (k : ℕ) (hk : k ≤ J) : D k / (r k)^2 ≤ S k := by
    refine (div_le_iff₀ (pow_pos (hr k hk) 2)).mpr ((h k hk).trans ?_)
    unfold S
    rw [add_mul,mul_comm T,mul_assoc c,Finset.sum_mul]
    apply le_of_eq
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [div_pow]; ring
  have all (k : ℕ) (hk : k ≤ J) : S k ≤ (1+c)^k*T := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have hh := one k hk'
      calc
        S (k+1) = S k + c*(D k/(r k)^2) := by
          unfold S
          rw [Finset.sum_range_succ,mul_add,add_assoc]
        _ ≤ S k + c*S k := by gcongr
        _ = (1+c)*S k := by ring
        _ ≤ (1+c)*((1+c)^k*T) := mul_le_mul_of_nonneg_left (ih hk') (by positivity)
        _ = (1+c)^(k+1)*T := by ring
  rw [mul_comm]
  exact (div_le_iff₀ (pow_pos (hr i hi) 2)).mp ((one i hi).trans (all i hi))

theorem Triangular.exponential (h : Triangular D r J T c)
    (ha : 0 < A) (hb : 0 < β) (hu : 0 ≤ U) (hc : 0 ≤ c)
    (hT : T ≤ Real.exp ((2+β/4)*A)*U)
    (hr : ∀ i ≤ J, 0 < r i) (he : ∀ i ≤ J, r i ≤ Real.exp (-β*A))
    (hk : (J:ℝ)*Real.log (1+c) ≤ β*A/2) (hi : i ≤ J) :
    D i ≤ Real.exp ((2-β)*A)*U := by
  have hx : (1+c)^i ≤ Real.exp (β*A/2) := by
    rw [← Real.exp_log (by positivity : 0 < (1+c)^i), Real.log_pow, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
      (Real.log_nonneg (by linarith only [hc]))).trans hk
  calc
    _ ≤ (r i)^2*((1+c)^i*T) := h.bound hc hr hi
    _ ≤ (r i)^2*((1+c)^i*(Real.exp ((2+β/4)*A)*U)) := by gcongr
    _ ≤ (Real.exp (-β*A))^2*(Real.exp (β*A/2)*(Real.exp ((2+β/4)*A)*U)) := by
      have := hr i hi
      gcongr
      exact he i hi
    _ = Real.exp ((2-5*β/4)*A)*U := by
      rw [← Real.exp_nat_mul,← mul_assoc (Real.exp (β*A/2)),← mul_assoc,← Real.exp_add,
        ← Real.exp_add]
      push_cast
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hb]) ha.le)) hu

end Critical.Tangent.Radii
