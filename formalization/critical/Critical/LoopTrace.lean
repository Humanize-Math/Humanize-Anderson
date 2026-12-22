import Critical.LoopSeries
import Critical.TensorMatrix

/-! A return-trace bound uniform in every finite selection of
frequencies. Only the image estimate at period one is needed. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}
variable (m : UnitTorusMollifier) {L ε ℓ : ℝ} {k : Grid 4}

theorem origin_series (ht : 0 < T) :
    HasSum (multiplier 1 T) (periodHeat4Real 1 T 0) := by
  apply Complex.hasSum_ofReal.mp
  refine (heat_series zero_lt_one ht 0).congr_fun fun k => ?_
  simp [spatialCharacter]

theorem trace_bound :
    ∃ C ≥ (0:ℝ), ∀ s : Finset (Grid 4), ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑ k ∈ s, freeHeatSymbol t (massiveFrequency 1 k) ≤ C*(1/t^2) := by
  obtain ⟨C,hC,h⟩ := periodHeat4Real_uniform
  refine ⟨2*C,by positivity,?_⟩
  intro s t ht hu
  have hh := origin_series ht
  calc
    _ ≤ ∑ k ∈ s, multiplier 1 t k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [multiplier,inv_one,one_pow,one_mul,freeHeatSymbol,massiveFrequency]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (le_add_of_nonneg_left zero_le_one) (neg_nonpos.mpr ht.le))
    _ ≤ periodHeat4Real 1 t 0 := by
      rw [← hh.tsum_eq]
      exact hh.summable.sum_le_tsum s (fun k _ => by unfold multiplier;positivity)
    _ ≤ _ := by
      have hb := h zero_lt_one ht 0
      rw [inv_one,one_pow,inv_pow,← one_div (t^2)] at hb
      have hc : 1 ≤ 1/t^2 := (one_le_div (by positivity)).mpr (pow_le_one₀ ht.le hu)
      linarith only [hb,mul_le_mul_of_nonneg_left hc hC]

end Critical.TwoLoop.Return
