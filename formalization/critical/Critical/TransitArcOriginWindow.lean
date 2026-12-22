import Critical.TransitArcOriginNear

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass
set_option maxHeartbeats 230000

variable {b C K γ D A σ s : ℝ}

def jumpLimit (K A b σ : ℝ) :=
  4000257*(20480*(2048*(overhead (K*(A^2)^4) (A^2)*(σ*Real.exp (-b*A)))))

structure JumpWindow (A b C γ D K : ℝ) : Prop where
  large : 1 ≤ A
  cells : ∀ {s : ℝ}, 0 < s → s ≤ 1 → CellBudget s (A^2) (K*(A^2)^4)
  radius : (C+b)*A+2 ≤ γ*A^2
  thick : 2 ≤ γ*A^2
  fee : ∀ {σ : ℝ}, 0 ≤ σ → D*A*jumpLimit K A b σ*A ≤ σ

theorem jump_windows (hb : 0 < b) (hγ : 0 < γ) (C D : ℝ) :
    ∃ K : ℝ, ∀ᶠ A in atTop, JumpWindow A b C γ D K := by
  obtain ⟨K,_,hk⟩ := cell_budget
  let U := D*(4000257*(20480*(2048*(1024*Real.exp 2*K^7))))
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(66:ℕ):ℝ) b hb).const_mul U
  rw [mul_zero] at he
  refine ⟨K,?_⟩
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((|C|+b+2)/γ)] with A ha hA hu
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hu) (zero_le_one.trans hA)
  have hc : 2 ≤ γ*A^2 := by
    linarith only [hh,hA,mul_nonneg (abs_nonneg C) (zero_le_one.trans hA),
      mul_nonneg hb.le (zero_le_one.trans hA)]
  refine ⟨hA,fun {_} hs ht => hk hs ht (one_le_pow₀ hA),?_,hc,?_⟩
  · linarith only [hh,hA,mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans hA)]
  intro σ hσ
  change U*(A^((66:ℕ):ℝ)*Real.exp (-b*A)) ≤ 1 at ha
  rw [Real.rpow_natCast] at ha
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left hσ ha)
  unfold U jumpLimit overhead
  ring

theorem JumpWindow.switch {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {U V : Tap → Slot Ω}
    (h : JumpWindow A b C γ D K) (hs : 0 < s) (ht : s ≤ 1) (hσ : 0 ≤ σ)
    (hu : SparseGap μ U V s A σ b C γ) :
    4000257*(20480*(2048*jumpCharge μ U V s)) ≤ jumpLimit K A b σ := by
  unfold jumpLimit
  gcongr
  exact hu.charge (h.cells hs ht) hσ h.radius h.thick

end Critical.Tangent.Cubic.Warm
