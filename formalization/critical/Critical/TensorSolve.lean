import Critical.TensorGreen

/-! Bounded perturbations of an elliptic sample.
The real part estimate is used only for existence and the norm bound.
Measurability follows separately from the positive shifted resolvent. -/
noncomputable section
namespace Critical.Modes.Sample
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] (d : Sample Ω)

/-- Continue the inverse with a common constant and then recover the
original sharper bound at the endpoint. V need not be self-adjoint. -/
theorem solve (ω : Ω) (V : Operator) {a : ℝ} (ha : 0 < a)
    (hc : ∀ u : UnitTorusDomain, ‖(u:UnitTorusL2)‖^2 ≤
      a*(⟪(d.A ω + V.toLinearMap.comp UnitTorusDomain.subtype) u,(u:UnitTorusL2)⟫_ℂ).re) :
    ∃ R : Operator, IsDomainInverse (d.A ω + V.toLinearMap.comp UnitTorusDomain.subtype) R ∧
      ‖R‖ ≤ a := by
  let T := d.A ω + V.toLinearMap.comp UnitTorusDomain.subtype
  have h₀ : Coercive d.ref.D (max a 2) 0 := by
    intro u
    rw [zero_mul,add_zero]
    have hn : 0 ≤ (⟪d.ref.D u,(u:UnitTorusL2)⟫_ℂ).re := by
      linarith only [d.ref.lower u,sq_nonneg ‖(u:UnitTorusL2)‖]
    exact (d.ref.lower u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  have ht : Coercive T a 0 := by
    intro u
    rw [zero_mul,add_zero]
    exact hc u
  have h₁ : Coercive T (max a 2) 0 := by
    intro u
    rw [zero_mul,add_zero]
    have hu : ‖(u:UnitTorusL2)‖^2 ≤ a*(⟪T u,(u:UnitTorusL2)⟫_ℂ).re := hc u
    have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hu) ha
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  have he (u : UnitTorusDomain) : T u = d.ref.D u + (d.V ω + V) (u:UnitTorusL2) :=
    add_assoc _ _ _
  obtain ⟨R,hr,_⟩ := h₀.solve h₁ d.ref.inv he
  exact ⟨R,hr,by simpa only [abs_of_pos ha,abs_zero,add_zero] using ht.estimate hr⟩

/-- The factor on the source space is bijective whenever both domain
inverses exist. This argument uses no symmetry of the perturbation. -/
private theorem inverse_factor {A T : Hamiltonian} {G R : Operator}
    (hg : IsDomainInverse A G) (hr : IsDomainInverse T R) (W : Operator)
    (ht : ∀ u : UnitTorusDomain, T u = A u + W (u:UnitTorusL2)) :
    R = G * Ring.inverse (1 + W*G) := by
  let F : Operator := 1 + W*G
  have hf (u : UnitTorusL2) : F u = T ⟨G u,hg.inDomain u⟩ := by
    rw [ht,hg.apply_inverse]
    rfl
  have he (u : UnitTorusL2) : R (F u) = G u := by
    rw [hf]
    exact hr.inverse_apply _
  have hu : IsUnit F := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · intro u v huv
      have hh : (⟨G u,hg.inDomain u⟩ : UnitTorusDomain) = ⟨G v,hg.inDomain v⟩ :=
        Subtype.ext ((he u).symm.trans ((congrArg R huv).trans (he v)))
      exact (hg.apply_inverse u).symm.trans ((congrArg A hh).trans (hg.apply_inverse v))
    · intro u
      let g : UnitTorusDomain := ⟨R u,hr.inDomain u⟩
      refine ⟨A g,?_⟩
      rw [hf]
      exact (congrArg T (Subtype.ext (hg.inverse_apply g))).trans (hr.apply_inverse u)
  have hh : R * F = G := ContinuousLinearMap.ext he
  change R = G * Ring.inverse F
  rw [← hh,mul_assoc,Ring.mul_inverse_cancel F hu,mul_one]

/-- Joint measurability on the scalar and operator variables avoids any
separability requirement on the algebra of all bounded operators. -/
private theorem measurable_factor (V : Operator) :
    Measurable (fun x : ℝ × Operator => x.2 *
      Ring.inverse (1 + (V - (x.1:ℂ) • (1:Operator))*x.2)) := by
  classical
  let F (x : ℝ × Operator) : Operator := 1 + (V - (x.1:ℂ) • (1:Operator))*x.2
  let S := F ⁻¹' {T | IsUnit T}
  let J (x : ℝ × Operator) := x.2 * Ring.inverse (F x)
  have hf : Continuous F := continuous_const.add
    ((continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).smul
      continuous_const)).mul continuous_snd)
  have hs : IsOpen S := (Units.isOpen (R := Operator)).preimage hf
  have hi : ContinuousOn (Ring.inverse : Operator → Operator) {T | IsUnit T} := by
    intro T hT
    obtain ⟨u,rfl⟩ := hT
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have hj : ContinuousOn J S :=
    continuous_snd.continuousOn.mul (hi.comp hf.continuousOn fun _ hx => hx)
  have hm := hj.measurable_piecewise (g := fun _ => (0:Operator))
    continuousOn_const hs.measurableSet
  have he : S.piecewise J (fun _ => 0) = J := by
    funext x
    by_cases hx : x ∈ S
    · exact Set.piecewise_eq_of_mem S _ _ hx
    · have h : ¬ IsUnit (F x) := hx
      rw [Set.piecewise_eq_of_not_mem S _ _ hx]
      change 0 = x.2 * Ring.inverse (F x)
      rw [Ring.inverse_non_unit _ h,mul_zero]
  rw [he] at hm
  exact hm

/-- At each sample remove the already measurable shift and insert V.
The chosen two-sided inverses are measurable in operator norm. -/
theorem inverse_measurable (V : Operator) {R : Ω → Operator}
    (h : ∀ ω, IsDomainInverse (d.A ω + V.toLinearMap.comp UnitTorusDomain.subtype) (R ω)) :
    Measurable R := by
  have he (ω : Ω) : R ω = d.resolver.R ω * Ring.inverse
      (1 + (V - (d.resolver.shift ω:ℂ) • (1:Operator))*d.resolver.R ω) := by
    apply inverse_factor (d.resolver.eqn ω) (h ω)
    intro u
    simp only [LinearMap.add_apply,LinearMap.comp_apply,Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe,ContinuousLinearMap.sub_apply]
    abel
  rw [funext he]
  exact (measurable_factor V).comp (d.resolver.ms.prodMk d.resolver.mr)

end Critical.Modes.Sample
