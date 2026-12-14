import FixedMass.PhysicalOrdinaryScheduleStep
import FixedMass.PhysicalRoughWindowPoly
import FixedMass.RareRayleighScales

/-! The operator and pointwise order on the selected sample are the
literal operators and additions in the original finite path. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem physicalScreeningOnSchedulePrefix_depth_eq {Ω : Type*} [MeasurableSpace Ω] {S : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin S → ScreeningRadius)
    {k l : ℕ} (hk : k ≤ S) (hl : l ≤ S) (h : k = l) :
    physicalScreeningOnSchedulePrefix m hm U q hk = physicalScreeningOnSchedulePrefix m hm U q hl := by
  subst l
  rfl

theorem physicalOrdinarySchedule_selected_step_chain
    {Ω : Type*} [MeasurableSpace Ω] {m : ℝ} (hm : 0 < m)
    {S : ℕ → ℕ} (U₀ : ℕ → ScreeningPotentialSection Ω) (q : ∀ n, Fin (S n) → ScreeningRadius)
    (cut : ℕ → ℕ → ℕ) (hcut : ∀ j n, cut j n ≤ S n)
    (step : ℕ → ∀ n, Fin (S n)) (ω : ∀ n, Ω × (Fin (S n) → UnitTorusCandidate))
    (hOrder : ∀ j n, cut j n ≤ cut 0 n)
    (hStep : ∀ j, ∀ᶠ n in atTop, cut j n = (step j n).val+1 ∧ cut (j+1) n = (step j n).val) :
    let U (j n : ℕ) : ScreeningPotentialSection Unit := (physicalScreeningOnSchedulePrefix m hm
      (U₀ n) (q n) (hcut j n)).reindex (fun _ ↦ ω n) measurable_const
    let W (j n : ℕ) := (U j n).operator ()
    let Q (j n : ℕ) := q n ∘ Fin.castLE (step j n).isLt
    (∀ j n x, (U 0 n).value ((),x) ≤ (U j n).value ((),x)) ∧
    ∀ j, ∀ᶠ n in atTop, W (j+1) n-W j n =
      (physicalScreeningLastJumpSection m hm (U₀ n) (Q j n)).operator
        (screeningPrefixView (step j n).isLt (ω n)) := by
  intro U W Q
  refine ⟨?_,?_⟩
  · intro j n x
    exact physicalScreeningOnSchedulePrefix_value_antitone m hm (U₀ n) (q n) (hOrder j n) (hcut 0 n) (ω n) x
  · intro j
    filter_upwards [hStep j] with n hn
    have ha := physicalScreeningOnSchedulePrefix_depth_eq m hm (U₀ n) (q n)
      (hcut j n) (step j n).isLt hn.1
    have hb := physicalScreeningOnSchedulePrefix_depth_eq m hm (U₀ n) (q n)
      (hcut (j+1) n) (Nat.le_of_lt (step j n).isLt) hn.2
    change (physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut (j+1) n)).operator (ω n) -
      (physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut j n)).operator (ω n) = _
    rw [ha,hb]
    exact physicalScreeningOnSchedulePrefix_sub_eq_lastJump m hm (U₀ n) (q n) (step j n) (ω n)

theorem physicalScreeningRoughCell_eq_at_selected_time
    {Ω : Type*} [MeasurableSpace Ω] {m α τ : ℝ} (hm : 0 < m) (hα : 0 < α) (hτ : 0 < τ)
    (U : ScreeningPotentialSection Ω) (ω : Ω) (z : UnitTorus) :
    physicalScreeningRoughCell hm hα (Real.sqrt_pos.2 hτ) U z ω =
      physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (Real.sqrt_pos.2 hτ)))
        (Real.sqrt τ) (effectivePotential (cutoffGreen m τ hm hτ) (U.operator ω)) z := by
  let r := Real.sqrt τ
  have hr : 0 < r := Real.sqrt_pos.2 hτ
  have ht : r^2 = τ := Real.sq_sqrt hτ.le
  have hK : cutoffGreen m (r^2) hm (pow_pos hr 2) = cutoffGreen m τ hm hτ := by
    have h {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x=y) : cutoffGreen m x hm hx = cutoffGreen m y hm hy := by
      subst y
      rfl
    exact h _ _ ht
  change physicalRoughKernelSupremum _ r (effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2))
    (U.operator ω)) z = _
  rw [hK]

end FixedMass
