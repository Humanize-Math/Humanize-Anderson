import FixedMass.Parameters

/-! The budget is fixed before the screening geometry. This keeps the
Rayleigh margin for the chosen LD budget throughout the continuation. -/

open Filter Set

noncomputable section
namespace FixedMass

/-- Select the heat smoothing time in the interval of v9, §3. -/
theorem exists_physicalFixedMass_geometric_parameters_v9 {strength J : ℝ}
    (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hJ : 1 ≤ J) :
    ∃ ν γ δ a α : ℝ, ν ∈ Ioo 0 1 ∧ 0 < γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4*(1-t)+γ < ldBudget strength ν t)) ∧
      0 < δ ∧ δ ≤ 1/4 ∧ 6*J*δ < 1-Real.sqrt (1-ν) ∧
      1 < a ∧ a^2 ≤ 1+δ/2 ∧ Real.log a ≤ Real.log (4/3) ∧
      0 < α ∧ α < 1/32 ∧ α*a^4 ≤ 1 := by
  obtain ⟨ν,hν,γ,hγ,hBudget⟩ := exists_common_budget hStrength hCrit
  let κ := 1-Real.sqrt (1-ν)
  have hκ : 0 < κ := by
    have hS := Real.sq_sqrt (sub_nonneg.mpr hν.2.le)
    have hN := Real.sqrt_nonneg (1-ν)
    dsimp only [κ]
    by_contra! h
    have hRoot : 1 ≤ Real.sqrt (1-ν) := by linarith only [h]
    nlinarith only [hν.1,hS,hRoot,mul_nonneg (sub_nonneg.mpr hRoot) hN]
  let δ := min (1/40:ℝ) (κ/(12*J))
  let a := 1+δ/16
  let α : ℝ := 1/64
  have hJ₀ := zero_lt_one.trans_le hJ
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hκ (mul_pos (by norm_num) hJ₀))
  have hδ₁ : δ ≤ 1/40 := min_le_left _ _
  have hδ₄ : δ ≤ 1/4 := hδ₁.trans (by norm_num)
  have hδκ : 6*J*δ < κ := by
    calc
      _ ≤ 6*J*(κ/(12*J)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = κ/2 := by field_simp [hJ₀.ne']; ring
      _ < κ := half_lt_self hκ
  have ha : 1 < a := by
    dsimp only [a]
    linarith only [hδ]
  have ha₄ : a ≤ 4/3 := by
    dsimp only [a]
    linarith only [hδ₁]
  have ha₂ : a^2 ≤ 1+δ/2 := by
    dsimp only [a]
    nlinarith only [hδ.le,hδ₁,mul_nonneg hδ.le (sub_nonneg.mpr hδ₄)]
  have hα : 0 < α := by norm_num [α]
  have hα₁ : α < 1/32 := by norm_num [α]
  refine ⟨ν,γ,δ,a,α,hν,hγ,hBudget,hδ,hδ₄,hδκ,ha,ha₂,
    Real.log_le_log (zero_lt_one.trans ha) ha₄,hα,hα₁,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ha.le) ha₄ 4) hα.le).trans (by norm_num [α])

theorem exists_physicalFixedMass_geometric_parameters {strength J : ℝ}
    (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hJ : 1 ≤ J) :
    ∃ ν γ δ a α : ℝ, ν ∈ Ioo 0 1 ∧ 0 < γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4*(1-t)+γ < ldBudget strength ν t)) ∧
      0 < δ ∧ δ ≤ 1/4 ∧ 6*J*δ < 1-Real.sqrt (1-ν) ∧
      1 < a ∧ a^2 ≤ 1+δ/2 ∧ Real.log a ≤ Real.log (4/3) ∧
      0 < α ∧ α ≤ 1/10 ∧ α*a^4 ≤ 1 := by
  obtain ⟨ν,γ,δ,a,α,hν,hγ,hBudget,hδ,hδ₄,hδκ,ha,ha₂,hlog,hα,hα₁,hStep⟩ :=
    exists_physicalFixedMass_geometric_parameters_v9 hStrength hCrit hJ
  exact ⟨ν,γ,δ,a,α,hν,hγ,hBudget,hδ,hδ₄,hδκ,ha,ha₂,hlog,hα,hα₁.le.trans (by norm_num),hStep⟩

theorem exists_physicalFixedMass_microscopic_constant {B : ℝ} (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ B*c^2 ≤ 1/8 := by
  let c := (8*(1+B))⁻¹
  have hD : 0 < 8*(1+B) := by positivity
  have hc : 0 < c := inv_pos.mpr hD
  have hc₁ : c ≤ 1 := (inv_le_one₀ hD).2 (by linarith only [hB])
  have hB' : B*c ≤ 1/8 := by
    dsimp only [c]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hD).2
    linarith only [hB]
  refine ⟨c,hc,hc₁,?_⟩
  calc
    B*c^2 = (B*c)*c := by ring
    _ ≤ B*c := mul_le_of_le_one_right (mul_nonneg hB hc.le) hc₁
    _ ≤ 1/8 := hB'

theorem varianceFlow_bounds_on_unit_interval {strength t : ℝ} (hStrength : 0 < strength)
    (hCrit : strength < lambdaCritical) (ht : t ∈ Icc 0 1) :
    strength^2 ≤ varianceFlow strength t ∧
      varianceFlow strength t ≤ strength^2/(discriminant strength) := by
  let a := strength^2/lambdaCritical^2
  have ha : 0 ≤ a := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD : discriminant strength ≤ 1-a*t :=
    sub_le_sub_left (mul_le_of_le_one_right ha ht.2) _
  have htD := (discriminant_pos hStrength hCrit).trans_le hD
  have htOne : 1-a*t ≤ 1 := sub_le_self _ (mul_nonneg ha ht.1)
  change strength^2 ≤ strength^2/(1-a*t) ∧ strength^2/(1-a*t) ≤ strength^2/(discriminant strength)
  exact ⟨(le_div_iff₀ htD).mpr ((mul_le_mul_of_nonneg_left htOne (sq_nonneg strength)).trans_eq (mul_one _)),
    div_le_div_of_nonneg_left (sq_nonneg strength) (discriminant_pos hStrength hCrit) hD⟩

end FixedMass

