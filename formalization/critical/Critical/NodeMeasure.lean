import Critical.NodeGate

/-! Measurability at all positive nodes, for arbitrary anisotropic
principal coefficients. Use one fixed bounded perturbation of a
measurable scalar resolvent. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {T W : UnitTorusOperator}

private theorem apply_measurable (W : Operator) :
    Measurable (fun z : Operator => z * Ring.inverse (1 + W*z)) := by
  classical
  let F (z : Operator) : Operator := 1 + W*z
  let S := F ⁻¹' {T | IsUnit T}
  let J (z : Operator) := z * Ring.inverse (F z)
  have hf : Continuous F := continuous_const.add (continuous_const.mul continuous_id)
  have hs : IsOpen S := (Units.isOpen (R := Operator)).preimage hf
  have hi : ContinuousOn (Ring.inverse : Operator → Operator) {T | IsUnit T} := by
    intro T hT
    obtain ⟨u,rfl⟩ := hT
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have hj : ContinuousOn J S :=
    continuous_id.continuousOn.mul (hi.comp hf.continuousOn (fun _ hz => hz))
  have hm := hj.measurable_piecewise (g := fun _ => (0:Operator))
    continuousOn_const hs.measurableSet
  have he : S.piecewise J (fun _ => 0) = J := by
    funext z
    by_cases hz : z ∈ S
    · exact Set.piecewise_eq_of_mem S _ _ hz
    · have h : ¬ IsUnit (F z) := hz
      rw [Set.piecewise_eq_of_not_mem S _ _ hz]
      change 0 = z * Ring.inverse (F z)
      rw [Ring.inverse_non_unit _ h,mul_zero]
  rw [he] at hm
  exact hm


theorem inverse_eq (hr : IsDomainInverse A R) (hi : IsDomainInverse (drive A W) T) :
    T = R * Ring.inverse (1+W*R) := by
  let B : Operator := 1+W*R
  have hf (u : UnitTorusL2) : B u = drive A W ⟨R u,hr.inDomain u⟩ := by
    rw [drive_apply,hr.apply_inverse]
    rfl
  have he (u : UnitTorusL2) : T (B u) = R u := by
    rw [hf]
    exact hi.inverse_apply _
  have hu : IsUnit B := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · intro u v huv
      have h : (⟨R u,hr.inDomain u⟩ : UnitTorusDomain) = ⟨R v,hr.inDomain v⟩ :=
        Subtype.ext ((he u).symm.trans ((congrArg T huv).trans (he v)))
      exact (hr.apply_inverse u).symm.trans ((congrArg A h).trans (hr.apply_inverse v))
    · intro f
      let u : UnitTorusDomain := ⟨T f,hi.inDomain f⟩
      refine ⟨A u,?_⟩
      have hh : (⟨R (A u),hr.inDomain _⟩ : UnitTorusDomain) = u :=
        Subtype.ext (hr.inverse_apply u)
      rw [hf,hh]
      exact hi.apply_inverse f
  have hh : T*B = R := ContinuousLinearMap.ext he
  calc
    T = T*(B*Ring.inverse B) := by rw [Ring.mul_inverse_cancel _ hu,mul_one]
    _ = _ := by rw [← mul_assoc,hh]

theorem measured {Z : Type} [MeasurableSpace Z] (b : Sample Z)
    {c : ℝ} (s : Schedule c) (i j k : ℕ) (hk : 0 < k) :
    Measurable (nodes (s.data i) (s.scalar i) b.A (j+1) k) := by
  let σ := damping s i k
  let W := addend s i (j+1)
  have he : nodes (s.data i) (s.scalar i) b.A (j+1) k =
      fun z => b.atDamping σ z * Ring.inverse (1+W*b.atDamping σ z) := by
    funext z
    exact inverse_eq (LocalAverage.base_inverse b z (damping_pos s i k hk))
      (actual_inverse b z s i j k hk).1
  rw [he]
  exact (apply_measurable W).comp (b.atDamping_measurable σ)

end Critical.Collar.Node
