import FixedMass.RareLowFrequency
import FixedMass.RareWeakLinearPassage

/-! Fixed tests of the extra (K V S) term vanish in the actual order
of limits. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem rareMarkedCorrection_inner {m α τ : ℝ} (hm : 0 < m) (hα : 0 ≤ α) (hτ : 0 < τ)
    (U : UnitTorusOperator) (k φ : UnitTorusL2) :
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα hτ
    let V := effectivePotential K U
    ⟪S φ,(K*V*S) k⟫_ℂ = ⟪K φ,(S*V*S) k⟫_ℂ := by
  intro K S V
  change ⟪S φ,K (V (S k))⟫_ℂ = ⟪K φ,S (V (S k))⟫_ℂ
  have h := DFunLike.congr_fun (terminalSmoothing_mul_cutoffGreen hm hα hτ) φ
  change S (K φ) = K (S φ) at h
  rw [← cutoffGreen_inner_symmetric hm hτ,← h,terminalSmoothing_inner_symmetric hα hτ]

theorem tendsto_rareMarkedCorrection_of_tests
    (S K : ℕ → ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (S₀ K₀ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (z wL : ℕ → ℕ → EuclideanRealL2) (w : ℕ → EuclideanRealL2)
    (hS : ∀ j φ, Tendsto (fun n => S j n φ) atTop (𝓝 (S₀ j φ)))
    (hK : ∀ j φ, Tendsto (fun n => K j n φ) atTop (𝓝 (K₀ j φ)))
    (hS₀ : ∀ φ, Tendsto (fun j => S₀ j φ) atTop (𝓝 φ))
    (hW : ∀ j φ, Tendsto (fun n => ⟪φ,wL j n⟫_ℝ) atTop (𝓝 ⟪φ,w j⟫_ℝ))
    (D : ℕ → ℝ) (hD : ∀ j, 0 ≤ D j) (hWBound : ∀ j, ∀ᶠ n in atTop, ‖wL j n‖ ≤ D j)
    (hOuter : Tendsto (fun j => ‖K₀ j‖*‖w j‖) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hZ : ∀ᶠ p in rareIteratedLimit, ‖z p.1 p.2‖ ≤ C)
    (hEq : ∀ φ, ∀ j, ∀ᶠ n in atTop, ⟪S j n φ,z j n⟫_ℝ = ⟪K j n φ,wL j n⟫_ℝ) :
    ∀ φ, Tendsto (fun p : ℕ × ℕ => ⟪φ,z p.1 p.2⟫_ℝ) rareIteratedLimit (𝓝 0) := by
  intro φ
  let a (j n : ℕ) := ⟪S j n φ,z j n⟫_ℝ
  let b (j : ℕ) := ⟪K₀ j φ,w j⟫_ℝ
  have ha (j : ℕ) : Tendsto (a j) atTop (𝓝 (b j)) := by
    have h := tendsto_inner_of_strong_left_weak_right (𝕜 := ℝ) (hD j) (hWBound j) (hK j φ) (hW j)
    exact h.congr' ((hEq φ j).mono (fun _ hx => hx.symm))
  have hb : Tendsto b atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun j => ?_)
      (show Tendsto (fun j => (‖K₀ j‖*‖w j‖)*‖φ‖) atTop (𝓝 0) by
        simpa only [zero_mul] using hOuter.mul_const ‖φ‖)
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ((mul_le_mul_of_nonneg_right
      ((K₀ j).le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
  have hL := tendsto_rareIterated_of_two_limits (a := a) (b := b) ha hb
  have hS' := tendsto_rareIterated_of_two_limits (a := fun j n => S j n φ) (b := fun j => S₀ j φ)
    (fun j => hS j φ) (hS₀ φ)
  have hd : Tendsto (fun p : ℕ × ℕ => ‖S p.1 p.2 φ-φ‖) rareIteratedLimit (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ × ℕ => φ) rareIteratedLimit (𝓝 φ) := tendsto_const_nhds
    simpa only [sub_self,norm_zero] using (hS'.sub hc).norm
  refine hL.congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (hZ.mono fun p hp => ?_)
    (show Tendsto (fun p : ℕ × ℕ => ‖S p.1 p.2 φ-φ‖*C) rareIteratedLimit (𝓝 0) by
      simpa only [zero_mul] using hd.mul_const C)
  rw [dist_eq_norm,← inner_sub_left]
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))

theorem tendsto_rareMarkedCorrection_pairing
    (z : ℕ → ℕ → EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ᶠ p in rareIteratedLimit, ‖z p.1 p.2‖ ≤ B)
    (hWeak : ∀ φ, Tendsto (fun p : ℕ × ℕ => ⟪φ,z p.1 p.2⟫_ℝ) rareIteratedLimit (𝓝 0))
    (v : ℕ → EuclideanRealL2) (v₀ : EuclideanRealL2) (hV : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun p : ℕ × ℕ => ⟪z p.1 p.2,v p.2⟫_ℝ) rareIteratedLimit (𝓝 0) := by
  have hV' := tendsto_rareIterated_of_two_limits (a := fun _ n => v n) (b := fun _ => v₀)
    (fun _ => hV) tendsto_const_nhds
  have hWeak' : ∀ φ, Tendsto (fun p : ℕ × ℕ => ⟪φ,z p.1 p.2⟫_ℝ) rareIteratedLimit
      (𝓝 ⟪φ,(0 : EuclideanRealL2)⟫_ℝ) := by
    intro φ
    simpa only [inner_zero_right] using hWeak φ
  have h := tendsto_inner_of_strong_left_weak_right (𝕜 := ℝ) hB hBound hV' hWeak'
  rw [inner_zero_right] at h
  exact h.congr' (.of_forall fun p => real_inner_comm _ _)

end FixedMass
