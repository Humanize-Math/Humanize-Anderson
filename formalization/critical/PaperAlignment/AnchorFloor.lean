import PaperAlignment.AnchorMoments
import FixedMass.CumulantCrudeGeometry
import FixedMass.PhysicalCandidateUncoveredPhase

/-! The cutoff error is paid on the full torus. This keeps the local term
independent of the number of cells in the expanding torus. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchFloorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open Set
local instance anchProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {n : ℕ} {r : ℝ}
local notation "Z" => Fin n → UnitTorus

theorem floor_weight (hr : 0 < r) (hu : r ≤ 1) (z : Z) :
    uvScaledExteriorWeight r 8 z ≤ (2/r)^8 := by
  have hd : uvVertexDiameter (Fin.cons 0 z) ≤ 1 := by
    unfold uvVertexDiameter
    apply Finset.sup'_le
    intro i _
    exact (unitTorus_dist_le_half _ _).trans (by norm_num)
  unfold uvScaledExteriorWeight
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (uvVertexDiameter_nonneg _) hr.le))
  rw [le_div_iff₀ hr,add_mul,one_mul,div_mul_cancel₀ _ hr.ne']
  linarith

theorem weighted_with_floor {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r T M D ε : ℝ}, 0 < r → r ≤ 1 → 0 ≤ T → 0 ≤ M → 0 ≤ D → 0 ≤ ε →
      ∀ f : (Fin n → UnitTorus) → ℂ, Continuous f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, ‖f z‖ ≤ D * Real.exp (-(γ * (uvVertexDiameter (Fin.cons 0 z) / r))) + ε) →
      (∫ z, uvScaledExteriorWeight r 8 z * ‖f z‖) ≤
        r^(4*n) * (16^n * T^(4*n) * (1+2*T)^8 * M + C*D*Real.exp (-(γ*T/4))) +
        (2/r)^8 * ε := by
  obtain ⟨C,hC,h⟩ := exists_weighted_cumulant_crude_integral_le hγ n
  refine ⟨C,hC,fun {r T M D ε} hr hu hT hM hD hε f hf hNear hFar => ?_⟩
  let g (z : Fin n → UnitTorus) : ℂ := (max (‖f z‖-ε) 0 : ℝ)
  let w := uvScaledExteriorWeight (n:=n) (L:=1) r 8
  have hg : Continuous g := Complex.continuous_ofReal.comp
    ((hf.norm.sub continuous_const).max continuous_const)
  have he (z) : ‖g z‖ = max (‖f z‖-ε) 0 := by
    unfold g
    rw [Complex.norm_real,Real.norm_of_nonneg (le_max_right _ _)]
  have he₁ (z) : ‖g z‖ ≤ M := by
    rw [he]; exact max_le ((sub_le_self _ hε).trans (hNear z)) hM
  have he₂ (z) : ‖g z‖ ≤ D * Real.exp (-(γ * (uvVertexDiameter (Fin.cons 0 z) / r))) := by
    rw [he]; exact max_le (sub_le_iff_le_add.mpr (hFar z)) (by positivity)
  have hi {J : (Fin n → UnitTorus) → ℂ} (hj : Continuous J) :
      Integrable (fun z => w z * ‖J z‖) :=
    ((uvScaledExteriorWeight_continuous r 8 1).mul hj.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let c := (2/r)^8 * ε
  have he₃ (z) : w z * ‖f z‖ ≤ w z * ‖g z‖ + c := by
    have hh : ‖f z‖ ≤ ‖g z‖ + ε := by rw [he]; exact sub_le_iff_le_add.mp (le_max_left _ _)
    have hw : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
    refine (mul_le_mul_of_nonneg_left hh hw).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (floor_weight hr hu _) hε)
  have ht := integral_mono (hi hf) ((hi hg).add (integrable_const c)) he₃
  rw [integral_add' (hi hg) (integrable_const c),integral_const,measureReal_univ_eq_one,one_smul] at ht
  exact ht.trans (add_le_add (h hr hT hM hD g hg.measurable he₁ he₂) le_rfl)

end Critical.Tangent.Anchored
end
