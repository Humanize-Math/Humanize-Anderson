import Critical.TransitArcSourceLow

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass
set_option maxHeartbeats 260000
local notation "I" => PAM4D.Grid 4

theorem finite_low : Set.Finite {k : I | Low k} := by
  let F (z : Fin 4 → ↥(Finset.Icc (-128:ℤ) 128)) : I := fun i => (z i).1
  refine (Set.finite_range F).subset ?_
  intro k hk
  have hh (i : Fin 4) : -128 ≤ k i ∧ k i ≤ 128 := by
    have hu : (periodicFrequency 1 k i)^2 ≤ 128 :=
      (Finset.single_le_sum (f:=fun i => (periodicFrequency 1 k i)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hk
    have he : periodicFrequency 1 k i = 2*Real.pi*(k i:ℝ) := by
      simp [periodicFrequency,gridPoint]
    rw [he,mul_pow] at hu
    have hp : (1:ℝ) ≤ (2*Real.pi)^2 := one_le_pow₀ (by linarith only [Real.two_le_pi])
    have hv := (le_mul_of_one_le_left (sq_nonneg (k i:ℝ)) hp).trans hu
    have hf : -128 ≤ (k i:ℝ) ∧ (k i:ℝ) ≤ 128 := by
      constructor <;> nlinarith only [hv,sq_nonneg ((k i:ℝ)-1),sq_nonneg ((k i:ℝ)+1)]
    exact_mod_cast hf
  exact ⟨fun i => ⟨k i,Finset.mem_Icc.mpr (hh i)⟩,rfl⟩

end Critical.Tangent.Cubic.Feed
