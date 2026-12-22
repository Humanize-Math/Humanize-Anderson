import Critical.FastClampStep
import Critical.FastGrowthTable

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastClampRowsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {W N σ ε : ℝ} {S : Table Ω} {E F G : ℕ → ℝ} {i : ℕ}

theorem compare_prefix {b p : ℕ → ℝ} {n i : ℕ} (hp : ∀ j < n, 0 ≤ p j)
    (hu : ∀ j < n, b j ≤ b (j+1)+p j) (hi : i ≤ n) :
    b 0 ≤ b i + ∑ j ∈ Finset.range n, p j ∧ b i ≤ b n + ∑ j ∈ Finset.range n, p j := by
  let c (j : ℕ) := b j + ∑ m ∈ Finset.range j, p m
  have hh (i k : ℕ) (h : i ≤ k) (hk : k ≤ n) : c i ≤ c k := by
    induction h with
    | refl => exact le_rfl
    | @step j h ih =>
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      unfold c
      rw [Finset.sum_range_succ]
      linarith only [hu j hk]
  have hc : c 0 = b 0 := by simp [c]
  exact ⟨hc.symm.le.trans ((hh _ _ (Nat.zero_le i) hi).trans (add_le_add_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
        (fun j hj _ => hp j (Finset.mem_range.mp hj))) _)),
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
      hp j ((Finset.mem_range.mp hj).trans_le hi))).trans (hh _ _ hi le_rfl)⟩

theorem scalar_strip {b : ℕ → ℝ} {p : ℕ → ℝ} {n i : ℕ}
    (hk : 1 ≤ K) (hn : 0 < N) (hε : K^2*ε ≤ 1/2)
    (hp : ∀ j < n, 0 ≤ p j) (hu : ∀ j < n, b j ≤ b (j+1)+p j)
    (ht : ∑ j ∈ Finset.range n, p j ≤ K/N*ε/2)
    (h₀ : 2/K ≤ N*b 0) (h₁ : N*b n ≤ K/4) (hi : i ≤ n) :
    0 < b i ∧ 1/b i ≤ K*N ∧ 2*b i ≤ K/N := by
  have hK := zero_lt_one.trans_le hk
  obtain ⟨hl,hr⟩ := compare_prefix hp hu hi
  have hh := mul_le_mul_of_nonneg_left ht hn.le
  have hx : N*(K/N*ε/2) = K*ε/2 := by field_simp; ring
  rw [hx] at hh
  have hm : K*ε/2 ≤ 1/K := by
    rw [le_div_iff₀ hK]
    linarith only [hε]
  have hz : K*ε/2 ≤ K/4 := by
    have hc : K*ε ≤ 1/2 := (le_of_mul_le_mul_left
      (show K*(K*ε) ≤ K*(1/2) by linarith only [hε,hk]) hK)
    linarith only [hc,hk]
  have hg : 1/K ≤ N*b i := by
    have hw : 2/K=1/K+1/K := by ring
    linarith only [hw,hh,hm,h₀,mul_le_mul_of_nonneg_left hl hn.le]
  have hb : 0 < b i := pos_of_mul_pos_right ((one_div_pos.mpr hK).trans_le hg) hn.le
  refine ⟨hb,(div_le_iff₀ hb).mpr ?_,(le_div_iff₀ hn).mpr ?_⟩
  · rw [mul_assoc]
    exact (div_le_iff₀' hK).mp hg
  linarith only [hh,hz,h₁,mul_le_mul_of_nonneg_left hr hn.le]

end Growth
end Critical.LinearFlow.Meter.Trace
