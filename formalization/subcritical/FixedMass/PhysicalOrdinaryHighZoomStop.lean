import FixedMass.RareRayleighEarlierRadius

/-! At any strict smaller relative scale, the observed ordinary cut is
in the preceding geometric stages. -/

open Filter PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

theorem eta_zero_eq_one_of_final_radius (d : RareRayleighScales)
    (hτ : ∀ n, d.τ 0 n = ((d.L n)⁻¹)^2) : d.η 0 = 1 := by
  have h (n : ℕ) : Real.sqrt (d.τ 0 n)/(d.L n)⁻¹ = 1 := by
    rw [hτ n,Real.sqrt_sq (inv_pos.mpr (d.hL₀ n).out).le]
    exact div_self (inv_pos.mpr (d.hL₀ n).out).ne'
  have h' : Tendsto (fun n ↦ Real.sqrt (d.τ 0 n)/(d.L n)⁻¹) atTop (𝓝 (1:ℝ)) :=
    tendsto_const_nhds.congr (fun n ↦ (h n).symm)
  exact tendsto_nhds_unique (d.relativeRadius_lim 0) h'

theorem ordinary_highZoom_clock_inputs (d : RareRayleighScales)
    {a barη : ℝ} (ha : 1 < a) (hBar : barη ≤ 1) (N : ℕ → ℕ) (T : ℕ → ℝ)
    (hN : ∀ n, 0 < N n) (hT : ∀ n, (N n:ℝ)*Real.log a ≤ T n)
    (hτ : ∀ n, d.τ 0 n = ((d.L n)⁻¹)^2) :
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let cut (j n : ℕ) := N n-j
    let stop (j n : ℕ) := if j=0 then T n else t (cut j n)
    (∀ j n, 0 ≤ stop j n ∧ stop j n ≤ T n) ∧
    ∀ j, d.η j < barη → ∀ n, cut j n < N n ∧ t (cut j n) ≤ stop j n ∧
      stop j n ≤ t (cut j n+1) ∧ stop j n ≤ T n := by
  intro t cut stop
  have hMono : Monotone t := fun _ _ hab ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (Real.log_pos ha).le
  have hT₀ (n : ℕ) : 0 ≤ T n := (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos ha).le).trans (hT n)
  have hStop (j n : ℕ) : 0 ≤ stop j n ∧ stop j n ≤ T n := by
    by_cases hj : j=0
    · simpa only [stop,if_pos hj] using And.intro (hT₀ n) (le_refl (T n))
    · simpa only [stop,if_neg hj] using And.intro
        (mul_nonneg (Nat.cast_nonneg (cut j n)) (Real.log_pos ha).le)
        ((hMono (Nat.sub_le (N n) j)).trans (hT n))
  refine ⟨hStop,?_⟩
  intro j hj n
  have hj₀ : j ≠ 0 := by
    intro he
    subst j
    rw [d.eta_zero_eq_one_of_final_radius hτ] at hj
    exact (not_lt_of_ge hBar) hj
  have hj₁ : 0 < j := Nat.pos_of_ne_zero hj₀
  refine ⟨Nat.sub_lt (hN n) hj₁,?_,?_,(hStop j n).2⟩
  · simp only [stop,if_neg hj₀,le_refl]
  · simpa only [stop,if_neg hj₀] using hMono (Nat.le_succ (cut j n))

end RareRayleighScales
end FixedMass

