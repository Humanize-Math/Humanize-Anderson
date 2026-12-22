import Critical.StayLine

/-! The complex displacement of one local potential. We work in
physical units, so a is g divided by the squared cell radius.
The auxiliary multiplier P need not be real or self-adjoint. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) (a σ : ℝ)

def base := b.A ω - (Complex.I*(σ:ℂ)) • UnitTorusDomain.subtype

def shift (z : ℂ) : UnitTorusOperator := -(z*a) • (P.adjoint * P)

def pencil (z : ℂ) : Readout.Hamiltonian :=
  base b ω σ + (shift P a z).toLinearMap.comp UnitTorusDomain.subtype

def inverse (z : ℂ) := resolved (pencil b ω P a σ z)

theorem base_form (u : UnitTorusDomain) :
    (⟪base b ω σ u,(u:UnitTorusL2)⟫_ℂ).im = σ*‖(u:UnitTorusL2)‖^2 := by
  have he : (⟪b.A ω u,(u:UnitTorusL2)⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp
      ((inner_conj_symm (𝕜 := ℂ) (u:UnitTorusL2) (b.A ω u)).trans (b.symmetric ω u u).symm)
  rw [base,LinearMap.sub_apply,LinearMap.smul_apply,Submodule.subtype_apply,
    inner_sub_left,inner_smul_left,inner_self_eq_norm_sq_to_K]
  simp [Complex.sub_im,Complex.mul_im,he,← Complex.ofReal_pow]

theorem pencil_form (z : ℂ) (u : UnitTorusDomain) :
    (⟪pencil b ω P a σ z u,(u:UnitTorusL2)⟫_ℂ).im =
      σ*‖(u:UnitTorusL2)‖^2 + z.im*a*‖P u‖^2 := by
  change (⟪base b ω σ u + (-(z*a) : ℂ) • P.adjoint (P u),(u:UnitTorusL2)⟫_ℂ).im = _
  rw [inner_add_left,Complex.add_im,base_form,inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_im,← Complex.ofReal_pow]

variable {σ a}
theorem base_inverse (hs : 0 < σ) :
    IsDomainInverse (base b ω σ) (b.atDamping σ ω) := b.atDamping_spec _ hs ω

def entrance (ha : 0 < a) (hs : 0 < σ) {z : ℂ} (hz : 0 ≤ z.im) :
    Entrance (pencil b ω P a σ z) σ⁻¹ where
  A := base b ω σ
  R := b.atDamping σ ω
  H := shift P a z
  a := 0
  b := σ⁻¹
  reference := base_inverse b ω hs
  shift _ := rfl
  start u := by rw [zero_mul,zero_add,base_form,inv_mul_cancel_left₀ hs.ne']
  finish u := by
    rw [zero_mul,zero_add,pencil_form,mul_add,inv_mul_cancel_left₀ hs.ne']
    exact le_add_of_nonneg_right (by positivity)
  bound := by simp [abs_of_pos (inv_pos.mpr hs)]

theorem spec (ha : 0 < a) (hs : 0 < σ) {z : ℂ} (hz : 0 ≤ z.im) :
    IsDomainInverse (pencil b ω P a σ z) (inverse b ω P a σ z) ∧
    ‖inverse b ω P a σ z‖ ≤ σ⁻¹ :=
  (entrance b ω P ha hs hz).resolved_spec

theorem signal (ha : 0 < a) (hs : 0 < σ) {z : ℂ} (hz : 0 ≤ z.im)
    (f : UnitTorusL2) :
    let R := inverse b ω P a σ z
    (⟪f,R f⟫_ℂ).im = σ*‖R f‖^2 + z.im*a*‖P (R f)‖^2 := by
  have hi := (spec b ω P ha hs hz).1
  have h := pencil_form b ω P a σ z ⟨_,hi.inDomain f⟩
  rw [hi.apply_inverse] at h
  exact h

end Critical.LocalAverage
