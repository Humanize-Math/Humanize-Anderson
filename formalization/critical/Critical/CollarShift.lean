import Critical.CollarDual

/-! The inverse for the other sign is the Hilbert space adjoint.
Use the opposite imaginary coercivity estimate at both endpoints. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) (a σ x : ℝ)

theorem signs : Dual (pencil b ω P a σ x) (pencil b ω P a (-σ) x) := by
  intro u v
  simp only [pencil,base,shift,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right,inner_smul_left,inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right,
    map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,b.symmetric ω]
  ring

variable {a σ}

theorem negative (hs : 0 < σ) : IsDomainInverse (base b ω (-σ)) (b.atDamping (-σ) ω) := by
  refine b.resolver.complex_spec ω (Complex.I*((-σ:ℝ):ℂ)) (b.basis ω)
    (b.energy ω) (b.mem ω) (b.eig ω) ?_
  intro j hj
  have he := congrArg Complex.im hj
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.zero_im] at he
  linarith

theorem mirror (ha : 0 < a) (hs : 0 < σ) :
    IsDomainInverse (pencil b ω P a (-σ) x) (LocalAverage.inverse b ω P a σ x).adjoint := by
  have h : Entrance (pencil b ω P a (-σ) x) σ⁻¹ := {
    A := base b ω (-σ)
    R := b.atDamping (-σ) ω
    H := shift P a x
    a := 0
    b := -σ⁻¹
    reference := negative b ω hs
    shift := fun _ => rfl
    start := fun u => by
      rw [zero_mul,zero_add,base_form,← mul_assoc,neg_mul_neg, inv_mul_cancel₀ hs.ne',one_mul]
    finish := fun u => by
      rw [zero_mul,zero_add,pencil_form,Complex.ofReal_im,zero_mul,zero_mul,add_zero,
        ← mul_assoc,neg_mul_neg,inv_mul_cancel₀ hs.ne',one_mul]
    bound := by simp [abs_of_pos (inv_pos.mpr hs)] }
  obtain ⟨U,hu,_⟩ := h.solve
  suffices (LocalAverage.inverse b ω P a σ x).adjoint = U by rwa [this]
  refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (signs b ω P a σ x).inverse (spec b ω P ha hs (Complex.ofReal_im x).ge).1 hu g f

end Critical.Collar
