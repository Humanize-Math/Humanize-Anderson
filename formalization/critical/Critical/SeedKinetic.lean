import Critical.LayerRun

/-! Spectral estimates for a single realized insertion sample.
Both estimates use the same normalized eigenvector of the actual
operator, without passing to a shifted or independently sampled copy. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type*} [MeasurableSpace Z] (d : Modes.Sample Z) (ω : Z)

/-- Relative kinetic control before restricting to an eigenvector. -/
theorem graph_bound (u : UnitTorusDomain) :
    ‖torusFreeGenerator 1 u‖ ≤ 2*(‖d.A ω u‖ + ‖d.V ω‖*‖(u:UnitTorusL2)‖) := by
  have h₁ := norm_sub_norm_le (torusFreeGenerator 1 u) (d.ref.D u)
  rw [norm_sub_rev] at h₁
  have h₂ := norm_sub_norm_le (d.ref.D u) (d.A ω u)
  rw [norm_sub_rev,show d.A ω u - d.ref.D u = d.V ω (u:UnitTorusL2) by
    rw [d.apply,add_sub_cancel_left]] at h₂
  linarith only [h₁,d.ref.near u,h₂.trans ((d.V ω).le_opNorm _)]

theorem energy_kinetic {N : ℝ} (h : ‖d.V ω‖ ≤ Real.exp (6*N)) (j : ℕ) :
    ‖torusFreeGenerator 1 ⟨d.basis ω j,d.mem ω j⟩‖ ≤
      4*(|d.energy ω j| + Real.exp (6*N)) := by
  have hh := graph_bound d ω ⟨d.basis ω j,d.mem ω j⟩
  rw [d.eig,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    (d.basis ω).orthonormal.norm_eq_one,mul_one,mul_one] at hh
  linarith only [hh,h,abs_nonneg (d.energy ω j),Real.exp_pos (6*N)]

/-- The coercive principal part contributes at least one half to each
Rayleigh quotient, before the bounded potential is subtracted. -/
theorem energy_floor (j : ℕ) : 1/2 - ‖d.V ω‖ ≤ d.energy ω j := by
  let u : UnitTorusDomain := ⟨d.basis ω j,d.mem ω j⟩
  have hu : ‖(u:UnitTorusL2)‖ = 1 := (d.basis ω).orthonormal.norm_eq_one j
  have he : (⟪d.A ω u,(u:UnitTorusL2)⟫_ℂ).re = d.energy ω j := by
    change (⟪d.A ω ⟨d.basis ω j,d.mem ω j⟩,d.basis ω j⟫_ℂ).re = _
    rw [d.eig,inner_smul_left]
    simp [inner_self_eq_norm_sq_to_K,(d.basis ω).orthonormal.norm_eq_one]
  rw [d.apply,inner_add_left,Complex.add_re] at he
  have hv : |(⟪d.V ω (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re| ≤ ‖d.V ω‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hu,mul_one]
    exact ((d.V ω).le_opNorm _).trans_eq (by rw [hu,mul_one])
  have hl := d.ref.lower u
  rw [hu,one_pow] at hl
  linarith only [he,hl,(abs_le.mp hv).1]

theorem energy_lower {N : ℝ} (h : ‖d.V ω‖ ≤ Real.exp (6*N)) (j : ℕ) :
    -Real.exp (6*N) ≤ d.energy ω j :=
  le_trans (by linarith only [h]) (energy_floor d ω j)

/-- Left inverse at unit damping on the common Fourier domain. -/
theorem inverse (u : UnitTorusDomain) :
    d.damped ω (d.A ω u - (((1:ℝ):ℂ)*Complex.I) • (u:UnitTorusL2)) = (u:UnitTorusL2) := by
  rw [Complex.ofReal_one,one_mul]
  exact (d.damped_spec ω).inverse_apply u

end Critical.Seed

