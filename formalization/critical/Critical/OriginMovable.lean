import Critical.OriginMoment

/-! A full neighborhood of moving cutoffs has summable moments.
There is no change in the heat time during differentiation. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Trajectory.FirstContact.Outer
variable {τ : ℝ}

theorem movable (h₁ : 2 < ε⁻¹) (h₂ : 4*φ.radius < ε⁻¹)
    (ht : 0 < τ) (hu : τ ≤ 1) (hQ : matrixCube Q (1/8)) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ i : Cutoff, i.ε = ε * Real.exp (-h) ∧
      Summable (TwoLoop.Return.first φ i.ε τ Q) ∧
      HasSum (lattice φ i.ε τ Q) (sumZ φ i.ε τ Q) := by
  obtain ⟨_,_,hf⟩ := first_control φ
  have hh : Tendsto (fun h => ε⁻¹ * Real.exp h) (𝓝 0) (𝓝 ε⁻¹) := by
    simpa only [Real.exp_zero,mul_one] using (Real.continuous_exp.tendsto 0).const_mul ε⁻¹
  filter_upwards [hh.eventually (eventually_gt_nhds h₁),hh.eventually (eventually_gt_nhds h₂)] with h h₃ h₄
  let L := ε⁻¹ * Real.exp h
  have hl : 2 < L := h₃
  have hx : 4*φ.radius < L := h₄
  have hp : 0 < L := by linarith only [hl]
  let i : Cutoff := ⟨L⁻¹,1,inv_pos.mpr hp,inv_lt_one_of_one_lt₀ (by linarith only [hl]),zero_lt_one⟩
  have hm := (hf hl.le hx.le ht hu hQ).1
  refine ⟨i,?_,hm,?_⟩
  · change (ε⁻¹ * Real.exp h)⁻¹ = _
    rw [mul_inv,inv_inv,Real.exp_neg]
  change HasSum (lattice φ L⁻¹ τ Q) (∑' k, lattice φ L⁻¹ τ Q k)
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le ?_ ?_ (hm.mul_left 4)
  · intro k
    have hc := covariance_nn φ L⁻¹ k
    unfold lattice
    dsimp only
    positivity
  intro k
  have hc : covariance φ L⁻¹ k ∈ Set.Icc (0:ℝ) 1 := spectrum_range _ _
  have hg := (matrixHeat Q hQ).pos k
  unfold lattice TwoLoop.Return.first
  rw [← mul_assoc (4:ℝ)]
  exact mul_le_mul (by nlinarith only [hc.1,hc.2]) (pow_le_of_le_one
    (cutoffGreenSymbol_pos ht hg).le ((cutoffGreenSymbol_le_time hg).trans hu)
    (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _) (mul_nonneg (by norm_num) hc.1)

end Critical.Tangent.Origin
