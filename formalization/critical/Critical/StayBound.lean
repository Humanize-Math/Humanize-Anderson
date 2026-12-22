import Critical.StayIdentity

/-! A quantitative operator comparison at the scalar height η.
The bound is uniform as long as η times the heat-damped inverse is
bounded. The extra scalar damping σ is removed only at this endpoint. -/
noncomputable section
namespace Critical.RealAxis.HeatData
open PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1000000

variable {z : Sample} {s : ℝ} (h : HeatData z s)
  {η C σ : ℝ} {Y X A : Op}

private theorem unit_bound {X : Op} {c : ℂ} (hk : ‖c‖*‖X‖ ≤ C) :
    ‖1 + c • X‖ ≤ 1+C :=
  (norm_add_le _ _).trans (add_le_add ((1 : Op).opNorm_le_bound zero_le_one
    (fun x => by rw [one_mul]; exact le_rfl))
    ((norm_smul_le _ _).trans hk))

theorem norm_shift (hη : 0 ≤ η) : ‖Complex.I*(η:ℂ)‖ = η := by
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hη]

include h in
theorem damped_bound (hη : 0 < η) (hC : 0 ≤ C)
    (hx : IsDomainInverse (heatDamp z.B z.P (Complex.I*(η:ℂ))) X)
    (hy : IsDomainInverse (damp z.H (Complex.I*(η:ℂ))) Y)
    (hX : ‖X‖ ≤ C/η) (hY : ‖Y‖ ≤ η⁻¹) :
    ‖Y - z.P * X * z.P‖ ≤ 2*(1+C)*HeatSymbol.time s := by
  have hp : ‖z.P*X*z.P‖ ≤ ‖X‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h.contract).trans ?_)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h.contract)
  have h₁ : ‖Complex.I*(η:ℂ)‖*‖z.P*X*z.P‖ ≤ C := by
    rw [norm_shift hη.le,mul_comm]
    exact (le_div_iff₀ hη).mp (hp.trans hX)
  have h₂ : ‖Complex.I*(η:ℂ)‖*‖Y‖ ≤ 1 := by
    rw [norm_shift hη.le,mul_comm]
    exact (le_div_iff₀ hη).mp (by rwa [one_div])
  rw [h.damped_identity hx hy]
  have hw : ‖z.W‖ ≤ HeatSymbol.time s := h.short
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (unit_bound h₁) hw (norm_nonneg _) (by positivity)))
    (unit_bound h₂) (norm_nonneg _) (mul_nonneg (by positivity) (HeatSymbol.time_pos _).le)).trans_eq ?_)
  ring

include h in
theorem extra_bound (hη : 0 < η) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hx : IsDomainInverse (heatDamp z.B z.P (Complex.I*(η:ℂ))) X)
    (hy : IsDomainInverse (damp z.H (Complex.I*(η:ℂ))) Y)
    (ha : IsDomainInverse (damp (heatDamp z.B z.P (Complex.I*(η:ℂ))) (Complex.I*(σ:ℂ))) A)
    (hX : ‖X‖ ≤ C/η) (hY : ‖Y‖ ≤ η⁻¹) (hs : σ*(C/η) ≤ 1/2) :
    ‖Y - z.P * X * z.P‖ + ‖A-X‖ ≤ 2*(1+C)*HeatSymbol.time s + 2*σ*(C/η)^2 := by
  obtain ⟨B,hB,-,he⟩ := small_shift (B := damp (heatDamp z.B z.P (Complex.I*(η:ℂ)))
    (Complex.I*(σ:ℂ))) (a := Complex.I*(σ:ℂ)) hx (fun _ => rfl) hX
      (by rw [norm_shift hσ]; exact hs)
  rw [hB.unique ha,norm_shift hσ] at he
  exact add_le_add (h.damped_bound hη hC hx hy hX hY) he

end Critical.RealAxis.HeatData
