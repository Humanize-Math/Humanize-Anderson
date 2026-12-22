import Critical.JointOffRatio

/-! The T:locrec induction. Constants are chosen before the number
of layers, the mesh and the oscillation functions. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open Filter Seed
open scoped Topology
set_option maxHeartbeats 670000

variable {a θ c C d : ℝ} {w : ℕ → ℝ} {n : ℕ}

structure Recursion (w : ℕ → ℝ) (n : ℕ) (θ C c d : ℝ) (F : ℕ → ℝ → ℝ) : Prop where
  bounded : ∀ j < n, ∀ R : ℝ, 0 ≤ R → F j R ≤ C
  compare : ∀ j < n, ∀ R : ℝ, d*w j ≤ R →
    F j R ≤ C*Real.exp (-(c*(R/w j))) +
      C*∑ i ∈ Finset.range j, (w j/w i)^2*F i (θ*R)

theorem decay (ha : 1 < a) (hc : 0 < c) (hθ : 1 < θ*a) (hC : 0 < C) (d : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {w : ℕ → ℝ} {n : ℕ}, Geometric w n a →
      ∀ {F : ℕ → ℝ → ℝ}, Recursion w n θ C c d F →
      ∀ j < n, ∀ R : ℝ, 0 ≤ R → F j R ≤ B*Real.exp (-(c*(R/w j))) := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hθ₀ := pos_of_mul_pos_left (zero_lt_one.trans hθ) ha₀.le
  let g := a^2-1
  have hg : 0 < g := by unfold g; nlinarith
  obtain ⟨T,hT,ht⟩ := Geometric.comparison ha hc hθ (by positivity : 0 < g/(2*C))
  let D := max T d
  let B := 2*C*Real.exp (c*D)
  have hB : 0 < B := by unfold B; positivity
  have hD : 1 ≤ D := hT.trans (le_max_left _ _)
  have hb : 2*C ≤ B := le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (mul_nonneg hc.le (zero_le_one.trans hD)))
  refine ⟨B,hB,?_⟩
  intro w n hw F hf j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj R hR
    by_cases h : D ≤ R/w j
    · have h₀ : d*w j ≤ R := (le_div_iff₀ (hw.pos j)).mp ((le_max_right _ _).trans h)
      have hh := ht hw hj ((le_max_left _ _).trans h)
      let E := Real.exp (-(c*(R/w j)))
      have he : 0 < E := Real.exp_pos _
      have hterm (i : ℕ) (hi : i ∈ Finset.range j) :
          (w j/w i)^2 * F i (θ*R) ≤ B*(g/(2*C)) * (w i/w j)^2 * E := by
        have hlt := Finset.mem_range.mp hi
        have h₁ := ih i hlt (hlt.trans hj) (θ*R) (mul_nonneg hθ₀.le hR)
        refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
        unfold E
        linarith only [mul_le_mul_of_nonneg_left (hh i hlt) hB.le]
      have hsum : C*(∑ i ∈ Finset.range j, (w j/w i)^2*F i (θ*R)) ≤ B/2*E := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hC.le).trans ?_
        rw [← Finset.sum_mul,← Finset.mul_sum]
        have heq : C * (B * (g/(2*C)) * (∑ i ∈ Finset.range j, (w i/w j)^2) * E) =
            B/2 * E * (g * (∑ i ∈ Finset.range j, (w i/w j)^2)) := by
          field_simp
          ring
        rw [heq]
        exact mul_le_of_le_one_right (by positivity) (hw.square_sum hj)
      refine (hf.compare j hj R h₀).trans ?_
      change C*E + _ ≤ B*E
      linarith only [hsum,mul_le_mul_of_nonneg_right hb he.le]
    · refine (hf.bounded j hj R hR).trans ?_
      change C ≤ 2*C * Real.exp (c*D) * Real.exp (-(c*(R/w j)))
      rw [mul_assoc,← Real.exp_add]
      have h₁ : 1 ≤ Real.exp (c*D + -(c*(R/w j))) :=
        Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le hc.le])
      exact (by linarith only [hC] : C ≤ 2*C).trans (le_mul_of_one_le_right (by positivity) h₁)

end Critical.Shield.Alarm.OffBall.Collar
