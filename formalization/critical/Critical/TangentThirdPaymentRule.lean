import Critical.TangentThirdResonance


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextPaymentRuleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {F G : I → ℂ}
local notation "K" => radiusTime t

theorem connector_lump (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :
    ‖(multiplier a t k:ℂ)‖ * weight (radiusTime t) k ≤ 8*(radiusTime t)^2 := by
  refine (connector_point a t k).trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr ?_))
  rw [matrixSymbol_one]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by have := pos t;positivity))
    (by change 0 ≤ 1 + frequency k;have : 0 ≤ frequency k := squareSum_nonneg _;positivity)

/-- Connected parts pay the heat trace. Products pay once per resonant
frequency, with no heat trace and no lost negative powers of the radius. -/
theorem connector_payment (a : RealAxis.HeatSymbol) (S : Finset I)
    (h : Price (K) C F) (hm : 0 ≤ M) (hoff : ∀ k ∉ S, G k = 0)
    (hG : ∀ k ∈ S, ‖G k‖*(K)^2 ≤ M*weight (K) k) :
    ‖∑' k, (multiplier a t k:ℂ) * (F k + G k)‖ ≤
      128*Stay.traceMass*C + (S.card:ℝ)*(8*M) := by
  have ht := pos t
  have hc := h.nonnegative
  let p (k : I) := (multiplier a t k:ℂ)
  let Z (k : I) := p k * (F k + G k)
  change ‖∑' k, Z k‖ ≤ _
  by_cases hz : Summable Z
  · have hh (k : I) : ‖Z k‖ ≤ ‖p k‖ * weight (K) k*C + (if k ∈ S then 8*M else 0) := by
      unfold Z
      rw [mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul,mul_assoc,mul_comm (weight (K) k)]
        exact mul_le_mul_of_nonneg_left (h.bound k) (norm_nonneg _)
      by_cases hk : k ∈ S
      · rw [if_pos hk,norm_mul]
        apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hG k hk) (norm_nonneg _)).trans
          (by rw [mul_left_comm, mul_comm 8 M,mul_assoc M]
              exact mul_le_mul_of_nonneg_left (connector_lump a t k) hm)
      simp [hk,hoff k hk]
    apply le_of_tendsto' hz.hasSum.norm
    intro u
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hh k).trans ?_)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul]
    obtain ⟨hs,hb⟩ := connector_trace a t
    have hu : u.filter (· ∈ S) ⊆ S := fun k hk => (Finset.mem_filter.mp hk).2
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((hs.sum_le_tsum _ (fun k _ => mul_nonneg (norm_nonneg _)
        (weight_pos ht k).le)).trans hb) hc)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hu)) (by positivity))
  rw [tsum_eq_zero_of_not_summable hz,norm_zero]
  have := Stay.traceMass_nonneg
  positivity

end Critical.Tangent.Cubic
