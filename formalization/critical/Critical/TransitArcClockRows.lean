import Critical.FastClampTable

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance arcClockRowsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 210000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {W N σ ε : ℝ} {S : Table Ω} {E F G : ℕ → ℝ} {i : ℕ}


variable {D T H U V : ℝ}

private theorem inverse_step (hx : 0 < x) (hy : 0 < y)
    (hu : y ≤ x + x^2*T) (ht : 0 ≤ T) : 1/x ≤ 1/y + T := by
  rcases le_total y x with h|h
  · exact (one_div_le_one_div_of_le hy h).trans (le_add_of_nonneg_right ht)
  rw [show 1/y + T = (1+T*y)/y by rw [add_div,mul_div_cancel_right₀ _ hy.ne'],
    div_le_div_iff₀ hx hy]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hx.le) ht
  linarith only [hu,he]

theorem reciprocal_rows {b t p : ℕ → ℝ} {n : ℕ}
    (ht : Monotone t) (hT : 0 ≤ T)
    (hp : ∀ i < n, 0 ≤ p i)
    (h₁ : ∀ i < n, b i ≤ b (i+1)+p i)
    (h₂ : ∀ i < n, b (i+1) ≤ b i + b i^2*(T*(t (i+1)-t i)) + p i)
    (ha : (∑ i ∈ Finset.range n, p i) < b 0)
    (hb : b 0 + (∑ i ∈ Finset.range n, p i) ≤ V)
    (hU : 0 < U)
    (hV : 1/U ≤ 1/V-T*(t n-t 0)) :
    b 0 - (∑ i ∈ Finset.range n, p i) ≤ b n ∧ b n ≤ U := by
  let s (i : ℕ) := ∑ l ∈ Finset.range i, p l
  let f (i : ℕ) := b i + (s n-s i)
  have he (i) (hi : i ≤ n) : b i ≤ f i :=
    le_add_of_nonneg_right (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hi) (fun l hl _ => hp l (Finset.mem_range.mp hl))))
  have hz (i) (hi : i ≤ n) : 0 < b i := by
    linarith only [ha,(compare_prefix hp h₁ hi).1]
  have hg (i) (hi : i ≤ n) : 0 < f i := (hz i hi).trans_le (he i hi)
  have hf : f 0 ≤ V := by simpa [f,s] using hb
  have h (i) (hi : i ≤ n) : 1/V ≤ 1/f i + T*(t i-t 0) := by
    induction i with
    | zero =>
      rw [sub_self,mul_zero,add_zero]
      exact one_div_le_one_div_of_le (hg _ hi) hf
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have hd := mul_nonneg hT (sub_nonneg.mpr (ht (Nat.le_succ i)))
      have hc : f (i+1) ≤ f i + f i^2*(T*(t (i+1)-t i)) := by
        have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hz i hi').le (he i hi') 2) hd
        have hs : s (i+1) = s i + p i := Finset.sum_range_succ _ _
        change b (i+1) + (s n - s (i+1)) ≤ b i + (s n - s i) + _
        linarith only [hx,h₂ i hi,hs]
      linarith only [ih hi',inverse_step (hg i hi') (hg _ hi) hc hd]
  refine ⟨sub_le_iff_le_add.mpr (compare_prefix hp h₁ le_rfl).1,?_⟩
  have hv : 1/U ≤ 1/f n := by linarith only [hV,h n le_rfl]
  exact (he _ le_rfl).trans ((one_div_le_one_div hU (hg n le_rfl)).mp hv)

end Growth
end Critical.LinearFlow.Meter.Trace
