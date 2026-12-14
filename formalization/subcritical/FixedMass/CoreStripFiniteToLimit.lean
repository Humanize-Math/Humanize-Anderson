import FixedMass.CoreStripPhysicalRates

/-! Passing from the pointwise mesh construction, whose core variance is
chosen on the event of validity, to the normalized coarse MGF limit. -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem eventually_normalized_log_mgf_of_coarse_mesh_bounds
    {I : Type*} {l : Filter I} (L z diag fullVar errOfDiag logMoment : I → ℝ)
    (covMass : I → ℂ) {θ v d colours A ε : ℝ} (p : ℕ) (hε : 0 < ε) (hvd : 0 ≤ d*v)
    (hL : Tendsto L l atTop) (hz : ∀ᶠ n in l, z n ≠ 0)
    (hCov : Tendsto (fun n ↦ (L n : ℂ)*covMass n) l (𝓝 (v : ℂ)))
    (hDiag : Tendsto diag l (𝓝 d)) (hErr : Tendsto (fun n ↦ L n * errOfDiag n) l (𝓝 0))
    (hDiff : ∀ᶠ n in l, ‖(fullVar n : ℂ) - (diag n : ℂ)*covMass n‖ ≤ errOfDiag n)
    (hFinite : ∀ᶠ n in l, ∃ E S V : ℝ,
      0 ≤ V ∧ 0 ≤ E ∧ E ≤ (L n)^(-20 : ℝ) ∧
      0 ≤ S ∧ S ≤ A*(1+Real.log (L n))^p*(L n)^(-3 : ℝ) ∧
      |Real.sqrt (fullVar n)-Real.sqrt V| ≤ Real.sqrt S+E ∧
      logMoment n ≤ (θ*L n*z n)^2/2*Real.exp ((L n)⁻¹) *
        ((1-2/Real.sqrt (L n))⁻¹*V+(colours*Real.sqrt (L n))*S+Real.sqrt (L n)*E^2)) :
    ∀ᶠ n in l, logMoment n/(L n*(z n)^2) ≤ θ^2/2*(v*d)+ε := by
  let Good (n : I) := ∃ E S V : ℝ, 0 ≤ V ∧ 0 ≤ E ∧ E ≤ (L n)^(-20 : ℝ) ∧
    0 ≤ S ∧ S ≤ A*(1+Real.log (L n))^p*(L n)^(-3 : ℝ) ∧
    |Real.sqrt (fullVar n)-Real.sqrt V| ≤ Real.sqrt S+E ∧
    logMoment n ≤ (θ*L n*z n)^2/2*Real.exp ((L n)⁻¹) *
      ((1-2/Real.sqrt (L n))⁻¹*V+(colours*Real.sqrt (L n))*S+Real.sqrt (L n)*E^2)
  classical
  let err (n : I) := if h : Good n then Classical.choose h else 0
  let strip (n : I) := if h : Good n then Classical.choose (Classical.choose_spec h) else 0
  let core (n : I) := if h : Good n then Classical.choose (Classical.choose_spec (Classical.choose_spec h)) else 0
  have hGood : ∀ᶠ n in l, 0 ≤ core n ∧ 0 ≤ err n ∧ err n ≤ (L n)^(-20 : ℝ) ∧
      0 ≤ strip n ∧ strip n ≤ A*(1+Real.log (L n))^p*(L n)^(-3 : ℝ) ∧
      |Real.sqrt (fullVar n)-Real.sqrt (core n)| ≤ Real.sqrt (strip n)+err n ∧
      logMoment n ≤ (θ*L n*z n)^2/2*Real.exp ((L n)⁻¹) *
        ((1-2/Real.sqrt (L n))⁻¹*core n+(colours*Real.sqrt (L n))*strip n+Real.sqrt (L n)*(err n)^2) := by
    filter_upwards [show ∀ᶠ n in l, Good n from hFinite] with n hn
    simpa only [core,strip,err,dif_pos hn] using Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hn))
  have hInv : Tendsto (fun n ↦ (L n)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  exact eventually_normalized_log_mgf_of_coarse_covariance L z (fun n ↦ (L n)⁻¹)
    fullVar core strip strip err logMoment covMass diag errOfDiag (B := 1) p hε hvd hL hz hInv hCov hDiag hErr hDiff
    (hGood.mono fun _ h ↦ h.1)
    (hGood.mono fun _ h ↦ ⟨h.2.2.2.1,le_rfl,h.2.2.2.2.1⟩)
    (hGood.mono fun _ h ↦ ⟨h.2.1,by simpa only [one_mul] using h.2.2.1⟩)
    (hGood.mono fun _ h ↦ h.2.2.2.2.2.1)
    (hGood.mono fun _ h ↦ h.2.2.2.2.2.2)

end FixedMass
