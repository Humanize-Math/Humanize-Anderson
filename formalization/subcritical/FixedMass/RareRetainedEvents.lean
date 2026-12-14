import FixedMass.RareRayleighBoundedZoomClipping

/-! A sequence of progressively restricted rare events retains its
original lower exponential rate. This leaves room for a second
selection with its own local Gaussian tests. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace FixedMass

theorem exists_rare_events_retaining_rate_and_avoiding_countably
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) {P : ℝ}
    (E : ℕ → Set Ω) (Bad : ℕ → ℕ → Set Ω)
    (hE : ∀ a > P, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*L n)) ≤ μ n (E n))
    (hBad : ∀ k, ∃ d > P, ∀ᶠ n in atTop, μ n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-d*L n))) :
    ∃ (θ : ℕ → ℕ) (E₀ : ℕ → Set Ω), StrictMono θ ∧
      (∀ a > P, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*L (θ n))) ≤ μ (θ n) (E₀ n)) ∧
      (∀ n, E₀ n ⊆ E (θ n)) ∧
      (∀ k n, k < n → ∀ ω ∈ E₀ n, ω ∉ Bad k (θ n)) := by
  let F : ℕ → ℕ → Set Ω := Nat.rec E (fun k G n ↦ G n \ Bad k n)
  have hF (k : ℕ) : ∀ a > P, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*L n)) ≤ μ n (F k n) := by
    induction k with
    | zero => exact hE
    | succ k ih =>
      obtain ⟨d,hd,hDb⟩ := hBad k
      exact retain_rare_rate_on_diff μ L hL hd (F k) (Bad k) ih hDb
  have hClean (k n : ℕ) (ω : Ω) (hω : ω ∈ F k n) : ω ∈ E n ∧ ∀ j < k, ω ∉ Bad j n := by
    induction k with
    | zero => exact ⟨hω,fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
      have h' : ω ∈ F k n \ Bad k n := hω
      obtain ⟨h₁,h₂⟩ := ih h'.1
      refine ⟨h₁,fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|hj'
      · exact h₂ j hj'
      · exact hj' ▸ h'.2
  let a (n : ℕ) := P+1/((n:ℝ)+1)
  have ha (n : ℕ) : P < a n := lt_add_of_pos_right _ (by positivity)
  have haLim : Tendsto a atTop (𝓝 P) := by
    simpa only [a,add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add P
  choose L₀ hL₀ using fun n ↦ eventually_atTop.1 (hF n (a n) (ha n))
  let θ : ℕ → ℕ := Nat.rec (L₀ 0) (fun n prev ↦ max (prev+1) (L₀ (n+1)))
  have hθ : StrictMono θ :=
    strictMono_nat_of_lt_succ (fun n ↦ (Nat.lt_succ_self _).trans_le (le_max_left _ _))
  have hθ₀ (n : ℕ) : L₀ n ≤ θ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  let E₀ (n : ℕ) := F n (θ n)
  refine ⟨θ,E₀,hθ,?_,fun n ω hω ↦ (hClean n (θ n) ω hω).1,
    fun k n hkn ω hω ↦ (hClean n (θ n) ω hω).2 k hkn⟩
  intro b hb
  filter_upwards [haLim.eventually_le_const hb,(hL.comp hθ.tendsto_atTop).eventually_ge_atTop (0:ℝ)] with n hn hnL
  have hRate : Real.exp (-b*L (θ n)) ≤ Real.exp (-a n*L (θ n)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hn) hnL)
  exact (ENNReal.ofReal_le_ofReal hRate).trans (hL₀ n (θ n) (hθ₀ n))

end FixedMass
