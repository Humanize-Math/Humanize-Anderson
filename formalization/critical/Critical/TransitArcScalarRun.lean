import Critical.TransitArcScalarStep
import Critical.TransitArcScalarJump

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin LinearFlow Set
set_option maxHeartbeats 320000

variable {N K d e b v R₀ R₁ r t : ℝ}
local notation "H" => Origin.root N

namespace Scalar

variable {tick : ℕ → ℝ} {i j : ℕ} {y δ : ℝ} {B V : ℕ → ℝ → ℝ}

def value (N d e : ℝ) (B V : ℕ → ℝ → ℝ) (n : ℕ) (u : ℝ) :=
  clock N d e (B n u) (V n u)

def Changes (tick : ℕ → ℝ) (i j : ℕ) (B V : ℕ → ℝ → ℝ) (N : ℝ) : Prop :=
  ∀ n ∈ Ico i j, let z := tick (n+1)
    |B (n+1) z - B n z| ≤ 1/N^9 ∧ |V (n+1) z - V n z| ≤ 1/N^9

theorem charges (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1)))
    (hj : y ∈ Icc (tick j) (tick (j+1))) (hn : Wide N) (hk : K ≤ (H)^75)
    (hc : ((Finset.Ico i j).card:ℝ) ≤ N^2/8)
    (hb : Each tick i j r y (fun n u => Range K N d e (B n u) ∧ |V n u| ≤ 1/(H)^25))
    (hv : Changes tick i j B V N) :
    jumps tick (value N d e B V) i j ≤ driftScale N 1 := by
  refine le_trans (b:=∑ _n ∈ Finset.Ico i j, 1/N^3) (Finset.sum_le_sum ?_) ?_
  · intro n hₙ
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hₙ
    have hz : tick (n+1) ∈ Icc r y :=
      ⟨hi.2.trans (hm (Nat.succ_le_succ hl)),(hm hu).trans hj.1⟩
    obtain ⟨h₁,h₂⟩ := hb n ⟨hl,hu.le⟩ _ (right_mem_Icc.mpr (hm (Nat.le_succ n))) hz
    obtain ⟨h₃,h₄⟩ := hb (n+1) ⟨hl.trans (Nat.le_succ n),hu⟩ _
      (left_mem_Icc.mpr (hm (Nat.le_succ (n+1)))) hz
    obtain ⟨h₅,h₆⟩ := hv n ⟨hl,hu⟩
    rw [Real.norm_eq_abs]
    exact turn hn hk h₁ h₃ h₂ h₄ h₅ h₆
  rw [Finset.sum_const,nsmul_eq_mul]
  exact total hn hc

theorem advance (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1)))
    (hj : y ∈ Icc (tick j) (tick (j+1))) (hij : i ≤ j) (hr : r ≤ y)
    (hn : Wide N) (hk : 2*K^5 ≤ (H)^2) (hd : δ < 1/200)
    (hr₀ : -3*N ≤ r) (hy : y ≤ 0) (h₀ : |value N d e B V i r| ≤ 2)
    (hf : Each tick i j r y (fun n u => Riccati K N d e r (B n) (V n) u))
    (h₁ : jumps tick (value N d e B V) i j ≤ driftScale N 1) :
    |value N d e B V j y - value N d e B V i r| ≤ N^(-(2*δ))/64 := by
  let Y := value N d e B V
  rw [← Real.norm_eq_abs,← mul_one (N^(-(2*δ)))]
  refine integrate_trace (Y:=Y) (F:=fun n => deriv (Y n)) (M:=fun _ _ => 0)
    (G:=fun _ _ => 0) hm hi hj hij hr hn zero_le_one hd hr₀ hy ?_ ?_ h₁ ?_
  · rw [mul_one,Real.norm_eq_abs]; exact h₀
  · intro n hl u ht hu
    obtain ⟨h₂,h₃⟩ := (hf n hl u ht hu).control hn hk
    refine ⟨h₂,hasDerivAt_const _ _,?_,?_⟩
    · rw [abs_zero]; positivity
    rw [zero_smul,sub_zero]
    exact h₃
  intro T
  simp only [jumps,zero_smul,sub_self,norm_zero,Finset.sum_const_zero]
  unfold driftScale
  positivity

end Scalar
end Critical.Tangent.Cubic.Feed
