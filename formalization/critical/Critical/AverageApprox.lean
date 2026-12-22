import Critical.AverageTruncate
import Critical.AverageCut
import Critical.AverageReference

/-! The projection used for the compressed resolvent is chosen once
from the positive reference, independently of the displacement. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

private theorem tail {n t E D σ : ℝ} (ht : 0 < t) (hs : 0 < σ)
    (hc : t⁻¹*σ⁻¹ ≤ Real.exp (5*n)) (he : E+D*Real.exp (-6*n) ≤ Real.exp (-5*n)) :
    E + D*Real.exp (-6*n) ≤ t*σ := by
  refine he.trans ?_
  rw [neg_mul,Real.exp_neg,← inv_inv (t*σ)]
  exact inv_anti₀ (by positivity) (by rwa [mul_inv])

private theorem corr_norm (a : RealAxis.HeatSymbol) {t : ℝ} (ht : 0 < t) :
    ‖Screen.corr a t‖ ≤ t⁻¹ := by
  have hh (s : ℝ) : ‖a.L s‖ ≤ (RealAxis.HeatSymbol.time s)⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  simpa only [Screen.corr,RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),
    Real.sq_sqrt ht.le] using hh (-Real.log (Real.sqrt t))

theorem approximation (C δ κ : ℝ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      ∀ {σ : ℝ}, 0 < σ → (w^2)⁻¹*σ⁻¹ ≤ Real.exp (5*n) →
      ∀ {P U : UnitTorusOperator} {z : UnitTorus} {A : Readout.Hamiltonian},
        Cube.Restricts P z (C*n*w) → IsDomainInverse A U →
        (∀ u : UnitTorusDomain, δ/w^2 * ‖(u:UnitTorusL2)‖^2 ≤
          (⟪A u,(u:UnitTorusL2)⟫_ℂ).re) →
        Decay.Error A (Decay.radial z w κ) (δ/2/w^2) →
        ‖U‖ ≤ δ⁻¹*w^2 → ∀ a : RealAxis.HeatSymbol,
        ∃ S : Submodule ℂ UnitTorusL2, ∃ _ : FiniteDimensional ℂ S,
          (Module.finrank ℂ S:ℝ) ≤ n^24 ∧ ∃ K : UnitTorusOperator,
            (∀ f, K f ∈ S) ∧ ‖P*U*Screen.corr a (w^2)-K‖ ≤ w^2*σ := by
  let B := Real.exp κ*(2/δ)
  have hB : 0 ≤ B := by unfold B; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),low_dim 2 6 (by norm_num),
    fee δ⁻¹ B (κ/3) hB (by positivity),eventually_ge_atTop (6*Real.pi*C)] with n hn hr he hC
  intro w hl hu σ hs hc P U z A hp hi hg hE hU a
  have hw := (Real.exp_pos _).trans_le hl
  have hn' := zero_lt_one.trans_le hn
  have ht := sq_pos_of_pos hw
  have hh : 0 < n^2*w := by positivity
  let X := restrict z (n^2*w)
  have hx : ‖P*U*(1-X)‖ ≤ (B*Real.exp (-(κ/3)*n^2))*w^2 := by
    have h₀ : ‖P*U*(1-X)‖ ≤ (Real.exp (κ*(1+2*Real.pi*(C*n))) *
        Real.exp (-(2*κ/3)*n^2))*(2/δ)*w^2 :=
      (Decay.off_diagonal hi hg hw hu hd hk.le hE hp (interior z hh)).trans_eq (by ring)
    have h₁ : Real.exp (κ*(1+2*Real.pi*(C*n))) * Real.exp (-(2*κ/3)*n^2) ≤
        Real.exp κ * Real.exp (-(κ/3)*n^2) := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hC (mul_nonneg hk.le hn'.le)]
    exact h₀.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2/δ)) ht.le).trans_eq
        (by unfold B; ring))
  obtain ⟨V,hV,hv,Z,hZ,hz⟩ := hr w hl hu (support z hh) (by positivity)
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hn (by decide)) (by norm_num)) hw.le) a
  let J := (w^2)⁻¹ • (P*U)
  let S := V.map J.toLinearMap
  refine ⟨S,inferInstance,(Nat.cast_le.mpr (Submodule.finrank_map_le _ _)).trans hv,J*Z,
    fun f => ⟨Z f,hZ f,rfl⟩,?_⟩
  exact (truncate ht hp.norm hU (corr_norm a ht) hx hz).trans (tail ht hs hc he)

end Critical.LocalAverage
