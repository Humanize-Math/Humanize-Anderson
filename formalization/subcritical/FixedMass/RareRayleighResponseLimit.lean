import FixedMass.RareRayleighPhysicalNorm

/-! The marked response on the growing physical tori. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

/-- The marked weak limit determines the norm of the actual periodic
screened inverse applied to the cutoff correction of the restricted test. -/
theorem tendsto_rareRayleighPhysicalResponse_norm_sq
    (L : ℕ → ℝ) (τ : ℕ → ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hτ₀ : ∀ j n, 0 < τ j n)
    (hL : Tendsto L atTop atTop) {m α : ℝ} (hm : 0 < m) (hα₀ : 0 ≤ α) (hα : α < 1)
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hηLim : Tendsto η atTop (𝓝 0))
    (hs : ∀ j, Tendsto (fun n => (L n)^2 * τ j n) atTop (𝓝 ((η j)^2)))
    (U : ℕ → ℕ → UnitTorusOperator)
    (hInv : ∀ j n, IsUnit (1 - U j n * cutoffGreen m (τ j n) hm (hτ₀ j n)))
    (hU : ∀ j n x y, ⟪U j n x,y⟫_ℂ = ⟪x,U j n y⟫_ℂ)
    (e : EuclideanRealL2) {C μ : ℝ} (hC : 0 ≤ C) :
    let K (j n : ℕ) := cutoffGreen m (τ j n) hm (hτ₀ j n)
    let S (j n : ℕ) := terminalSmoothing α (τ j n) hα₀ (hτ₀ j n)
    let W (j n : ℕ) := (1+K j n * effectivePotential (K j n) (U j n))*S j n
    let J (j n : ℕ) := S j n * effectiveMarked (K j n) (U j n) * S j n
    let x (n : ℕ) := @rareTorusComplexify (L n) (hL₀ n) (@rareCenteredTorusRestriction (L n) (hL₀ n) e)
    let V (j n : ℕ) := @rareTransportOperator (L n) (hL₀ n)
      (screenedInverse m (τ j n) hm (hτ₀ j n) (U j n) * freeCorrection m (τ j n) hm (hτ₀ j n)) (x n)
    (∀ᶠ p in rareIteratedLimit, ‖W p.1 p.2‖ ≤ C) →
    Tendsto (fun p : ℕ × ℕ => ⟪e,@rareCenteredRealize (L p.2) (hL₀ p.2)
      (@rareTransportOperator (L p.2) (hL₀ p.2) (J p.1 p.2)) e⟫_ℝ) rareIteratedLimit (𝓝 (μ*‖e‖ ^ (2 : ℕ))) →
    Tendsto (fun p : ℕ × ℕ => ‖V p.1 p.2‖ ^ (2 : ℕ)) rareIteratedLimit (𝓝 (μ*‖e‖ ^ (2 : ℕ))) := by
  intro K S W J x V hW hJ
  let m' (n : ℕ) := m/(L n)^2
  let s (j n : ℕ) := (L n)^2*τ j n
  have hs₀ (j n : ℕ) : 0 < s j n := mul_pos (sq_pos_of_pos (hL₀ n).out) (hτ₀ j n)
  have hm' : Tendsto m' atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hL).pow 2 |>.const_mul m
    simpa only [m',Function.comp_def,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,div_eq_mul_inv,inv_pow] using h
  let z (j n : ℕ) := @rareTorusCompensatedHeat (L n) (hL₀ n) α (m' n) (s j n) hα (hs₀ j n) (x n)
  let W' (j n : ℕ) := @rareTransportOperator (L n) (hL₀ n) (W j n)
  have hW' : ∀ᶠ p in rareIteratedLimit, ‖W' p.1 p.2‖ ≤ C := hW.mono fun p hp => by
    letI : Fact (0 < L p.2) := hL₀ p.2
    change ‖rareTransportOperator (L p.2) (W p.1 p.2)‖ ≤ C
    rw [rareTransportOperator_norm]
    exact hp
  have hx (n : ℕ) : ‖x n‖ ≤ ‖e‖ := by
    letI : Fact (0 < L n) := hL₀ n
    let I := (centeredTorusL2Embedding (L n)).toContinuousLinearMap
    have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      rw [one_mul]
      exact le_of_eq ((centeredTorusL2Embedding (L n)).norm_map f)
    have hI' : ‖I.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hI
    change ‖rareTorusComplexify (L n) (rareCenteredTorusRestriction (L n) e)‖ ≤ _
    rw [rareTorusComplexify_norm,rareCenteredTorusRestriction_eq_adjoint]
    exact (I.adjoint.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hI' (norm_nonneg _)).trans_eq (one_mul _))
  have hz (j n : ℕ) : ‖z j n‖ ≤ ‖x n‖ := by
    letI : Fact (0 < L n) := hL₀ n
    let H := rareTorusCompensatedHeat (L := L n) α (m' n) (s j n) hα (hs₀ j n)
    exact (H.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (rareTorusCompensatedHeat_norm_le hα (div_nonneg hm.le (sq_nonneg _)) (hs₀ j n))
      (norm_nonneg _)).trans_eq (one_mul _))
  have hNear : Tendsto (fun p : ℕ × ℕ => ‖z p.1 p.2-x p.2‖) rareIteratedLimit (𝓝 0) :=
    tendsto_rareRayleigh_compensated_input_distance L m' s hL₀ hs₀ hL hm' η hη hηLim hs hα e
  have hMarked : Tendsto (fun p : ℕ × ℕ => ‖W' p.1 p.2 (x p.2)‖ ^ (2 : ℕ))
      rareIteratedLimit (𝓝 (μ*‖e‖ ^ (2 : ℕ))) := hJ.congr' (.of_forall fun p => by
    letI : Fact (0 < L p.2) := hL₀ p.2
    have h := rareTransport_marked_norm_sq (L p.2) hm hα₀ (hτ₀ p.1 p.2) (U p.1 p.2)
      (hInv p.1 p.2) (hU p.1 p.2) e
    change ‖W' p.1 p.2 (x p.2)‖ ^ (2 : ℕ) = ⟪e,rareCenteredRealize
      (rareTransportOperator (L p.2) (J p.1 p.2)) e⟫_ℝ at h
    exact h.symm)
  have hXZ : ∀ᶠ p in rareIteratedLimit, ‖z p.1 p.2‖+‖x p.2‖ ≤ ‖e‖+‖e‖ :=
    .of_forall fun p => add_le_add ((hz p.1 p.2).trans (hx p.2)) (hx p.2)
  have h := tendsto_rareMarkedResponse_norm_sq W' x z hC hW' hXZ hNear hMarked
  refine h.congr' (.of_forall fun p => congrArg (fun v => ‖v‖ ^ (2 : ℕ)) ?_)
  letI : Fact (0 < L p.2) := hL₀ p.2
  change W' p.1 p.2 (z p.1 p.2) = V p.1 p.2
  have hFactor := screenedInverse_mul_freeCorrection_marked hm hα₀ hα (hτ₀ p.1 p.2) (hInv p.1 p.2)
  change screenedInverse m (τ p.1 p.2) hm (hτ₀ p.1 p.2) (U p.1 p.2) *
    freeCorrection m (τ p.1 p.2) hm (hτ₀ p.1 p.2) =
    W p.1 p.2 * rareCompensatedHeat α m (τ p.1 p.2) hα (hτ₀ p.1 p.2) at hFactor
  dsimp only [V,W',z]
  rw [hFactor,rareTransportOperator_mul (L p.2) (W p.1 p.2) (rareCompensatedHeat α m (τ p.1 p.2) hα (hτ₀ p.1 p.2)),
    ContinuousLinearMap.mul_apply,rareTorusCompensatedHeat_rescale]

end FixedMass

