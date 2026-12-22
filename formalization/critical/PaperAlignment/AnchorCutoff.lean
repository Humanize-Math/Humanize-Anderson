import PaperAlignment.AnchorFloor
import PaperAlignment.AnchorInsertion

/-! Scale cancellation in the near and far estimates of §T:block. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

variable {k : ℕ} {r : ℝ}

def normalized (k : ℕ) (r : ℝ) (f : Relative k → ℂ) (z : Relative k) :=
  ((r^(6*k):ℝ):ℂ) * f z

theorem dimensionless {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (V T : Kernel Ω) (z : Relative (k+1)) :
    normalized (k+1) r (variation P V T) z =
      Cubic.markedCumulant P (slots (((r^6:ℝ):ℂ) • V) (((r^6:ℝ):ℂ) • T) z) := by
  rw [← variation_eq,variation_smul,normalized,pow_mul,Complex.ofReal_pow]

theorem expense_scale (hr : 0 < r) (hk : 0 < k) (f : Relative k → ℂ) :
    expense k r f * r^(4*(2*k-1)) =
      ∫ z, uvScaledExteriorWeight r 8 z * ‖normalized k r f z‖ := by
  have he : r ^ (4-2*(k:ℤ)) * r^(4*(2*k-1)) = r^(6*k) := by
    rw [← zpow_natCast,← zpow_add₀ hr.ne',← zpow_natCast]
    congr 1
    omega
  have h (z : Relative k) : uvScaledExteriorWeight r 8 z * ‖normalized k r f z‖ =
      r^(6*k) * (uvScaledExteriorWeight r 8 z * ‖f z‖) := by
    rw [normalized,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    ring
  simp_rw [h]
  rw [integral_const_mul,expense,ordinaryCumulantNorm,scaledCumulantNorm,mul_right_comm,he]

def nearPrice (k : ℕ) (T : ℝ) :=
  (16:ℝ)^(2*k-1) * T^(4*(2*k-1)) * (1+2*T)^8

def floorPrice (k : ℕ) (r ε : ℝ) := 2^8 * ε / r^(8+4*(2*k-1))

theorem cutoff_bound {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r T M D ε : ℝ}, 0 < r → r ≤ 1 → 0 ≤ T → 0 ≤ M → 0 ≤ D → 0 ≤ ε →
      ∀ f : Relative k → ℂ, Continuous f → (∀ z, ‖normalized k r f z‖ ≤ M) →
      (∀ z, ‖normalized k r f z‖ ≤
        D * Real.exp (-(γ * (uvVertexDiameter (Fin.cons 0 z) / r))) + ε) →
      expense k r f ≤ nearPrice k T * M + C*D*Real.exp (-(γ*T/4)) + floorPrice k r ε := by
  obtain ⟨C,hC,h⟩ := weighted_with_floor hγ (2*k-1)
  refine ⟨C,hC,fun {r T M D ε} hr hu hT hM hD hε f hf hNear hFar => ?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos hr (4*(2*k-1)))
  rw [expense_scale hr hk]
  refine (h hr hu hT hM hD hε (normalized k r f) (continuous_const.mul hf) hNear hFar).trans_eq ?_
  rw [add_mul,mul_comm (nearPrice _ _ * _ + _)]
  unfold nearPrice
  congr 1
  rw [floorPrice,pow_add,div_pow]
  field_simp
  ring

end Critical.Tangent.Anchored
end
