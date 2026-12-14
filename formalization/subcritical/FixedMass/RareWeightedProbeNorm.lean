import FixedMass.RareWeightedProbeFamily

/-! The exact weighted size of a fixed compact test is finite and can
normalize the test before its exceptional event is enumerated. -/

open Function Metric PAM4D Set
open scoped NNReal

noncomputable section
namespace FixedMass

def rareWeightedProbeNorm (f : Coordinates 4 → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ (1+‖x‖)^12*‖f x‖)

theorem bddAbove_rareWeightedProbe_values (f : C(Coordinates 4, ℝ))
    (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) :
    BddAbove (Set.range fun x ↦ (1+‖x‖)^12*‖f x‖) := by
  let g (x : Coordinates 4) := (1+‖x‖)^12*f x
  have hg : Continuous g := ((continuous_const.add continuous_norm).pow _).mul f.continuous
  have hGc : HasCompactSupport g := by
    apply hf.mono
    intro x hx hZero
    exact hx (by simp [g,hZero])
  obtain ⟨B,hB⟩ := hGc.exists_bound_of_continuousOn hg.continuousOn
  have hAll (x : Coordinates 4) : (1+‖x‖)^12*‖f x‖ ≤ max B 0 := by
    have hEq : ‖g x‖ = (1+‖x‖)^12*‖f x‖ := by
      dsimp only [g]
      rw [norm_mul,Real.norm_of_nonneg (by positivity)]
    rw [← hEq]
    by_cases hx : x ∈ tsupport g
    · exact (hB x hx).trans (le_max_left _ _)
    · have hZero : g x = 0 := not_ne_iff.mp (fun hn ↦ hx (subset_tsupport _ hn))
      rw [hZero,norm_zero]
      exact le_max_right _ _
  exact ⟨max B 0,fun _ ⟨x,hx⟩ ↦ hx ▸ hAll x⟩

theorem le_rareWeightedProbeNorm (f : C(Coordinates 4, ℝ))
    (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) (x : Coordinates 4) :
    (1+‖x‖)^12*‖f x‖ ≤ rareWeightedProbeNorm f :=
  le_csSup (bddAbove_rareWeightedProbe_values f hf) (mem_range_self x)

theorem rareWeightedProbeNorm_le (f : Coordinates 4 → ℝ) (A : ℝ)
    (hA : ∀ x, (1+‖x‖)^12*‖f x‖ ≤ A) : rareWeightedProbeNorm f ≤ A :=
  csSup_le (range_nonempty _) (fun _ ⟨x,hx⟩ ↦ hx ▸ hA x)

theorem rareWeightedProbeNorm_nonneg (f : C(Coordinates 4, ℝ))
    (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) : 0 ≤ rareWeightedProbeNorm f :=
  (by positivity : 0 ≤ (1+‖(0:Coordinates 4)‖)^12*‖f 0‖).trans (le_rareWeightedProbeNorm f hf 0)

theorem eq_zero_of_rareWeightedProbeNorm_eq_zero (f : C(Coordinates 4, ℝ))
    (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) (h : rareWeightedProbeNorm f = 0) : f = 0 := by
  ext x
  have hB := le_rareWeightedProbeNorm f hf x
  rw [h] at hB
  have hp : 0 < (1+‖x‖)^12 := by positivity
  have hn : ‖f x‖ ≤ 0 := (nonpos_of_mul_nonpos_right hB hp)
  exact norm_le_zero_iff.mp hn

theorem rareWeightedProbe_normed_le_one (f : C(Coordinates 4, ℝ))
    (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) (h : 0 < rareWeightedProbeNorm f) (x : Coordinates 4) :
    (1+‖x‖)^12*‖((rareWeightedProbeNorm f)⁻¹ • f : C(Coordinates 4, ℝ)) x‖ ≤ 1 := by
  rw [ContinuousMap.smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  calc
    _ = (rareWeightedProbeNorm f)⁻¹*((1+‖x‖)^12*‖f x‖) := by ring
    _ ≤ (rareWeightedProbeNorm f)⁻¹*rareWeightedProbeNorm f :=
      mul_le_mul_of_nonneg_left (le_rareWeightedProbeNorm f hf x) (inv_nonneg.mpr h.le)
    _ = 1 := inv_mul_cancel₀ h.ne'

end FixedMass
