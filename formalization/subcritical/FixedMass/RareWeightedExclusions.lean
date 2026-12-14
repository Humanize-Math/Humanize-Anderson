import FixedMass.RareSelectedWeightedError
import Mathlib.Logic.Encodable.Basic

/-! Each finite-width nonlinear test has its own exceptional event.
Countable selection imposes only the current finite list. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace FixedMass

abbrev RareWeightedTestIndex := ℕ × ℕ × ℕ × ℕ × ℕ

def rareWeightedExclusions {Ω : ℕ → Type*}
    (Bad : RareWeightedTestIndex → ∀ n : ℕ, Set (Ω n)) (k n : ℕ) : Set (Ω n) :=
  match Encodable.decode (α := RareWeightedTestIndex) k with
  | none => ∅
  | some i => Bad i n

theorem rareWeightedExclusions_eventually_rate
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (L : ℕ → ℝ) (P : ℝ)
    (Bad : RareWeightedTestIndex → ∀ n : ℕ, Set (Ω n))
    (hBad : ∀ i, ∃ J > P, ∀ᶠ n in atTop,
      μ n (Bad i n) ≤ ENNReal.ofReal (Real.exp (-(J*L n)))) :
    ∀ k, ∃ J > P, ∀ᶠ n in atTop,
      μ n (rareWeightedExclusions Bad k n) ≤ ENNReal.ofReal (Real.exp (-(J*L n))) := by
  intro k
  cases h : Encodable.decode (α := RareWeightedTestIndex) k with
  | none =>
      refine ⟨P+1,lt_add_of_pos_right _ zero_lt_one,.of_forall fun n ↦ ?_⟩
      rw [rareWeightedExclusions,h]
      simp only [measure_empty,zero_le]
  | some i =>
      obtain ⟨J,hJ,hRate⟩ := hBad i
      refine ⟨J,hJ,hRate.mono fun n hn ↦ ?_⟩
      rw [rareWeightedExclusions,h]
      exact hn

theorem eventually_rareWeighted_bound_on_retained_samples
    {Ω : ℕ → Type*} (ρ : ℕ → ℕ) (ω : ∀ n : ℕ, Ω (ρ n))
    (η : ℕ → ℝ) (ρobs : ℕ → ℕ → ℝ) (barη C : ℝ) (p : ℕ)
    (x y : RareWeightedTestIndex → ∀ n : ℕ, Ω n → ℝ)
    (A : RareWeightedTestIndex → ℝ) (e : RareWeightedTestIndex → ℕ → ℝ) :
    let Bad (i : RareWeightedTestIndex) (n : ℕ) :=
      if η i.1 < barη then
        {a | C*(ρobs i.1 n)^2*(1+|Real.log (ρobs i.1 n)|)^p*A i+e i n < ‖x i n a-y i n a‖}
      else ∅
    (∀ k, ∀ᶠ n in atTop, ω n ∉ rareWeightedExclusions Bad k (ρ n)) →
    ∀ i, η i.1 < barη → ∀ᶠ n in atTop,
      ‖x i (ρ n) (ω n)-y i (ρ n) (ω n)‖ ≤
        C*(ρobs i.1 (ρ n))^2*(1+|Real.log (ρobs i.1 (ρ n))|)^p*A i+e i (ρ n) := by
  intro Bad hBad i hi
  filter_upwards [hBad (Encodable.encode i)] with n hn
  simp only [rareWeightedExclusions,Encodable.encodek,Bad,if_pos hi,mem_setOf_eq,not_lt] at hn
  exact hn

end FixedMass
