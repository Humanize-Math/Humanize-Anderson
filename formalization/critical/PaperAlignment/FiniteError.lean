import PaperAlignment.FiniteBubble

/-! Uniform O(ℓ⁻²) of the actual Fourier finite-part error for every derivative. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ} {Q : Entries}

open scoped ContDiff

theorem B_error :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ ≥ 1, ∀ n : ℕ, ∀ Q ∈ interior,
      ‖iteratedFDeriv ℝ n (fun A => bubble m ℓ A - d A * Real.log ℓ - B m A) Q‖ ≤
        loss n * K / ℓ^2 := by
  obtain ⟨K,hK,h⟩ := tail_derivatives m
  refine ⟨factor*K,mul_pos factor_pos hK,?_⟩
  intro ℓ hℓ n Q hQ
  have ht := one_le_pow₀ hℓ (n:=2)
  have he : EqOn (fun A => bubble m ℓ A - d A * Real.log ℓ - B m A)
      (factor • tail m (ℓ^2)) interior := fun _ hA => bubble_split m hℓ hA
  have hd := iteratedFDerivWithin_congr (𝕜:=ℝ) he hQ n
  rw [iteratedFDerivWithin_of_isOpen n interior_open hQ,
    iteratedFDerivWithin_of_isOpen n interior_open hQ] at hd
  have hs : ContDiffAt ℝ n (tail m (ℓ^2)) Q :=
    (contDiffOn_infty.mp (tail_smooth m ht) n).contDiffAt
      (isOpen_ball.mem_nhds (interior_cube hQ))
  rw [hd,iteratedFDeriv_const_smul_apply hs]
  refine (norm_smul_le factor (iteratedFDeriv ℝ n (tail m (ℓ^2)) Q)).trans ?_
  rw [Real.norm_of_nonneg factor_pos.le]
  exact (mul_le_mul_of_nonneg_left (h _ ht n Q (interior_cube hQ))
    factor_pos.le).trans_eq (by ring)

theorem B_formula (hQ : Q ∈ interior) (hs : ∀ i j, Q i j = Q j i) :
    Tendsto (fun ℓ => bubble m ℓ Q - d₀/Real.sqrt (Matrix.of Q).det * Real.log ℓ)
      atTop (𝓝 (B m Q)) ∧ C m Q = 5/8 - B m Q / (d₀/Real.sqrt (Matrix.of Q).det) := by
  rw [← tensor_eq hs]
  exact ⟨B_limit m hQ,rfl⟩

end Critical.TwoLoop.Return.FinitePart
