import Critical.MeanChange
import Critical.AlarmScalePowers

/-! The two-endpoint exponential estimate gives the weighted
relative norm directly. A small power loss trades the nonuniform
height for spatial decay. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 270000


namespace Mean
variable {κ H K : ℝ} {α l : ℕ}

def read (F : Ends (Fin 1) → ℂ) : Profile :=
  F ∘ Segment.site physicalMeanEndpointOrder

theorem read_cont {F : Ends (Fin 1) → ℂ} (h : Continuous F) : Continuous (read F) :=
  h.comp (Segment.site_cont _)

theorem read_weight (hk : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x K : ℝ} {F : Ends (Fin 1) → ℂ},
      0 ≤ K → Continuous F → Spread κ (Real.exp x) K F → rawCost x (read F) ≤ C*K := by
  obtain ⟨C,hC,h⟩ := exists_scaledCumulantNorm_meanRelativeKernel_le_of_exp hk
  refine ⟨C,hC,?_⟩
  intro x K F hK hF hs
  let r := Real.exp x
  have hr := Real.exp_pos x
  let G (p : Pair) := F (ends p)
  have he : Continuous ends := by
    apply continuous_pi
    rintro ⟨i,b⟩
    cases b
    · exact continuous_fst
    · exact continuous_snd
  have hh := h (r := r) hr (B := K/r^2) (by unfold r; positivity)
    G (hF.comp he).measurable (fun y => by
      have hh := hs (ends (0,y)) (0,true) (0,false)
      change ‖G (0,y)‖ ≤ K/r^6 * Real.exp (-(κ*(dist y 0/r))) at hh
      refine hh.trans_eq ?_
      congr 1
      rw [div_eq_mul_inv,div_eq_mul_inv,inv_pow,mul_assoc,← mul_inv,← pow_add])
  have heq : read F = meanRelativeKernel G := by
    funext z
    apply congrArg F
    funext j
    rcases j with ⟨j,b⟩
    fin_cases j
    cases b <;> rfl
  rw [rawCost,heq]
  have hnorm : scaledCumulantNorm 2 r (meanRelativeKernel G) =
      r^2 * scaledCumulantNorm 0 r (meanRelativeKernel G) := by
    simp only [scaledCumulantNorm,zpow_zero,zpow_ofNat,pow_zero,one_mul]
  exact hnorm.le.trans ((mul_le_mul_of_nonneg_left hh (sq_nonneg r)).trans_eq (by
    unfold r
    field_simp))

theorem read_small (hK : 0 ≤ K) (hH : 0 ≤ H) (hk : 0 < κ)
    (ha : α+5 ≤ l) (hl : l ≤ 3072) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} {F : Ends (Fin 1) → ℂ},
      Continuous F → Spread κ (Real.exp x) K F →
      Height x (H*tiny N^l) F → rawCost x (read F) ≤ tiny N^α := by
  obtain ⟨J,hJ,hj⟩ := read_weight (by positivity : 0 < κ/769)
  filter_upwards [tiny_margins (J*(H+K)),eventually_ge_atTop (1:ℝ)] with N hp hn
  intro x F hF hs hb
  have ht := tiny_pos (zero_lt_one.trans_le hn)
  have ht' := tiny_small hn
  have hg := hs.refine_bound (by positivity : 0 < tiny N^4) hb
  have he := hj (by positivity) hF hg
  rw [← pow_mul] at he
  have h₀ : (tiny N^4)⁻¹ * (H*tiny N^l) ≤ H*tiny N^(α+1) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ H*tiny N^((α+1)+4) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hH
      _ = _ := by rw [pow_add]; ring
  have h₁ : tiny N^(4*768)*K ≤ K*tiny N^(α+1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hK
  refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) hJ).trans ?_)
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le α),pow_nonneg ht.le α]

end Mean
end Critical.Shield.Alarm.Mass.Force
