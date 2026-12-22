import Critical.AverageInverse

/-! Holomorphic continuation in the displacement variable, up to and
across the real axis at fixed positive damping. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {A T : Readout.Hamiltonian} {R S V : UnitTorusOperator}

private theorem unit (hi : IsDomainInverse A R) (hj : IsDomainInverse T S)
    (ht : ∀ u : UnitTorusDomain, T u = A u + V (u:UnitTorusL2)) :
    IsUnit (1 + V*R) := by
  let F : UnitTorusOperator := 1 + V*R
  have hf (u : UnitTorusL2) : F u = T ⟨R u,hi.inDomain u⟩ := by
    rw [ht,hi.apply_inverse]; rfl
  have he (u) : S (F u) = R u := by rw [hf]; exact hj.inverse_apply _
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro u v huv
    have hh : (⟨R u,hi.inDomain u⟩ : UnitTorusDomain) = ⟨R v,hi.inDomain v⟩ :=
      Subtype.ext ((he u).symm.trans ((congrArg S huv).trans (he v)))
    exact (hi.apply_inverse u).symm.trans ((congrArg A hh).trans (hi.apply_inverse v))
  · intro u
    let g : UnitTorusDomain := ⟨S u,hj.inDomain u⟩
    refine ⟨A g,?_⟩
    change F _ = _
    rw [hf]
    exact (congrArg T (Subtype.ext (hi.inverse_apply g))).trans (hj.apply_inverse u)

private theorem local_formula (hi : IsDomainInverse A R)
    (ht : ∀ u : UnitTorusDomain, T u = A u + V (u:UnitTorusL2))
    (hu : IsUnit (1 + V*R)) : resolved T = R * Ring.inverse (1+V*R) := by
  classical
  let F : UnitTorusOperator := 1 + V*R
  have hf (u : UnitTorusL2) : F u = T ⟨R u,hi.inDomain u⟩ := by
    rw [ht,hi.apply_inverse]; rfl
  let S := R * Ring.inverse F
  have hs : IsDomainInverse T S := by
    refine ⟨fun u => hi.inDomain (Ring.inverse F u),?_,?_⟩
    · intro u
      exact (hf (Ring.inverse F u)).symm.trans
        (DFunLike.congr_fun (Ring.mul_inverse_cancel F hu) u)
    · intro u
      have hh : F (A u) = T u := (hf _).trans (congrArg T (Subtype.ext (hi.inverse_apply u)))
      rw [← hh]
      change R ((Ring.inverse F * F) (A u)) = _
      rw [Ring.inverse_mul_cancel F hu,ContinuousLinearMap.one_apply,hi.inverse_apply]
  have hex : ∃ U, IsDomainInverse T U := ⟨S,hs⟩
  rw [resolved,dif_pos hex]
  exact hex.choose_spec.unique hs

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) (a : ℝ)

theorem analytic (ha : 0 < a) (hs : 0 < σ) {z : ℂ} (hz : 0 ≤ z.im) :
    AnalyticAt ℂ (inverse b ω P a σ) z := by
  let G := b.atDamping σ ω
  let F (u : ℂ) : UnitTorusOperator := 1 + shift P a u * G
  have hi := base_inverse b ω hs
  have hu : IsUnit (F z) := unit hi (spec b ω P ha hs hz).1 (V := shift P a z) (fun _ => rfl)
  have he : AnalyticAt ℂ (fun u : ℂ => -(u*a)) z :=
    (analyticAt_id.mul analyticAt_const).neg
  have hf : AnalyticAt ℂ F z :=
    analyticAt_const.add ((he.fun_smul analyticAt_const).mul analyticAt_const)
  have hr : AnalyticAt ℂ Ring.inverse (F z) := by
    rw [← hu.unit_spec]
    exact analyticAt_inverse hu.unit
  have hb : AnalyticAt ℂ (fun u => G * Ring.inverse (F u)) z :=
    analyticAt_const.mul (hr.comp (f := F) hf)
  apply hb.congr
  filter_upwards [hf.continuousAt.eventually (Units.isOpen.eventually_mem hu)] with u h
  exact (local_formula hi (T := pencil b ω P a σ u) (V := shift P a u) (fun _ => rfl) h).symm

end Critical.LocalAverage
