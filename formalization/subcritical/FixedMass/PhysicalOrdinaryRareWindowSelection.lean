import FixedMass.PhysicalOrdinaryRareWindow
import FixedMass.RareRoughPolyChart

/-! The fixed-radius and fixed-window physical exclusions are a
countable family on the same rare realizations. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem exists_physicalOrdinary_countable_window_exclusions
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (ell r : ℕ → ℝ) (o : ℕ → UnitTorus) {P : ℝ}
    (J : ℕ → ∀ n, Ω n → UnitTorus → ℝ)
    (hLocal : ∀ j M : ℕ, ∃ d > P, ∀ᶠ n in atTop, ∃ E : Set (Ω n),
      MeasurableSet E ∧ μ n E ≤ ENNReal.ofReal (Real.exp (-d*ell n)) ∧
      ∀ ω ∉ E, ∀ z ∈ Metric.closedBall (o n) ((M:ℝ)*r n), J j n ω z = 0) :
    ∃ Bad : ℕ → ∀ n, Set (Ω n),
      (∀ k n, MeasurableSet (Bad k n)) ∧
      (∀ k, ∃ d > P, ∀ᶠ n in atTop, μ n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-d*ell n))) ∧
      ∀ j M : ℕ, ∀ᶠ n in atTop, ∀ ω ∉ Bad (Nat.pair j M) n,
        ∀ z ∈ Metric.closedBall (o n) ((M:ℝ)*r n), J j n ω z = 0 := by
  classical
  choose d hd hD using hLocal
  let Good (k n : ℕ) (E : Set (Ω n)) :=
    MeasurableSet E ∧ μ n E ≤ ENNReal.ofReal (Real.exp (-d (Nat.unpair k).1 (Nat.unpair k).2*ell n)) ∧
      ∀ ω ∉ E, ∀ z ∈ Metric.closedBall (o n) (((Nat.unpair k).2:ℝ)*r n),
        J (Nat.unpair k).1 n ω z = 0
  let Bad (k n : ℕ) : Set (Ω n) := if h : ∃ E, Good k n E then h.choose else ∅
  have hBad (k : ℕ) : ∀ᶠ n in atTop, Good k n (Bad k n) := by
    filter_upwards [hD (Nat.unpair k).1 (Nat.unpair k).2] with n hn
    have h : ∃ E, Good k n E := hn
    simpa only [Bad,dif_pos h] using h.choose_spec
  refine ⟨Bad,?_,?_,?_⟩
  · intro k n
    by_cases h : ∃ E, Good k n E
    · simpa only [Bad,dif_pos h] using h.choose_spec.1
    · simpa only [Bad,dif_neg h] using (MeasurableSet.empty : MeasurableSet (∅ : Set (Ω n)))
  · exact fun k ↦ ⟨_,hd (Nat.unpair k).1 (Nat.unpair k).2,(hBad k).mono (fun _ h ↦ h.2.1)⟩
  · intro j M
    refine (hBad (Nat.pair j M)).mono ?_
    intro n h
    have h' := h.2.2
    simpa only [Nat.unpair_pair] using h'

theorem eventually_physicalOrdinary_chart_window_zero
    {Ω : ℕ → Type*} (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (o : ℕ → UnitTorus)
    (u : ∀ n, Ω n) (J : ∀ n, Ω n → UnitTorus → ℝ)
    {χ : Coordinates 4 → ℝ} (hχ : HasCompactSupport χ)
    (hZero : ∀ M : ℕ, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (o n) ((M:ℝ)*r n), J n (u n) z = 0) :
    ∀ᶠ n in atTop, ∀ x : Coordinates 4, χ x ≠ 0 →
      (r n)^2*J n (u n) (rareRoughCellProjection (r n) (o n) x) = 0 := by
  obtain ⟨C,hC⟩ := hχ.isBounded.subset_closedBall (0 : Coordinates 4)
  let M := ⌈max 0 C⌉₊
  have hMC : C ≤ (M:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  filter_upwards [hZero M] with n hn
  intro x hx
  have hDist : dist x (0:Coordinates 4) ≤ (M:ℝ) := (Metric.mem_closedBall.mp (hC (subset_tsupport _ hx))).trans hMC
  have hEq : rareRoughCellProjection (r n) (o n) 0 = o n := by
    rw [rareRoughCellProjection,smul_zero]
    exact add_zero _
  have hD := dist_rareRoughCellProjection_le (hr n).le (o n) x 0
  rw [hEq] at hD
  have hBall : rareRoughCellProjection (r n) (o n) x ∈ Metric.closedBall (o n) ((M:ℝ)*r n) :=
    Metric.mem_closedBall.mpr (hD.trans ((mul_le_mul_of_nonneg_left hDist (hr n).le).trans_eq (mul_comm _ _)))
  rw [hn _ hBall,mul_zero]

end FixedMass
