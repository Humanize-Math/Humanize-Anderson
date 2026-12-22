import Critical.StayAux
import Critical.ReadoutLine
import Critical.MaskedDamping
import Critical.TensorSolve
import Mathlib.Analysis.Analytic.Constructions

/-!
# The scalar contour with two dampings, T:lift

At each point with positive total scalar damping, continue from the
ordinary scalar resolvent by the coercive estimate on the common domain.
A local resolvent formula then proves analyticity in the scalar shift.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact
open FixedMass PAM4D MeasureTheory Filter Topology Readout RealAxis
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] (b : Modes.Sample Ω) (x : Ω)

def lineOp (P : Op) (η σ : ℝ) (q : ℂ) : Op :=
  resolved (damp (dual (b.A x) P η σ) q)

private theorem sample_real (u : UnitTorusDomain) :
    (⟪b.A x u,(u:UnitTorusL2)⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp
    ((inner_conj_symm (𝕜 := ℂ) (u:UnitTorusL2) (b.A x u)).trans (b.symmetric x u u).symm)

variable {P : Op} {η σ : ℝ} {q : ℂ}

theorem line_form (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ)
    (η σ : ℝ) (q : ℂ) (u : UnitTorusDomain) :
    (⟪damp (dual (b.A x) P η σ) q u,(u:UnitTorusL2)⟫_ℂ).im =
      η*‖P u‖^2 + (σ+q.im)*‖(u:UnitTorusL2)‖^2 := by
  change (⟪b.A x u - (Complex.I*(η:ℂ)) • P (P u) -
    (Complex.I*(σ:ℂ)) • (u:UnitTorusL2) - q • (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).im = _
  rw [inner_sub_left,inner_sub_left,inner_sub_left,inner_smul_left,inner_smul_left,
    inner_smul_left,hp,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  simp [Complex.sub_im,Complex.mul_im,sample_real b x,← Complex.ofReal_pow]
  ring

private def lineEntrance (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ)
    (hη : 0 ≤ η) (hs : 0 < σ + q.im) :
    Entrance (damp (dual (b.A x) P η σ) q) (σ + q.im)⁻¹ where
  A := damp (b.A x) (Complex.I*((σ + q.im:ℝ):ℂ))
  R := b.atDamping (σ + q.im) x
  H := (Complex.I*((σ + q.im:ℝ):ℂ)) • (1:Op) - (Complex.I*(η:ℂ)) • (P*P) -
    (Complex.I*(σ:ℂ)) • (1:Op) - q • (1:Op)
  a := 0
  b := (σ + q.im)⁻¹
  reference := b.atDamping_spec _ hs x
  shift u := by
    simp only [damp,dual,heatDamp,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]
    abel
  start u := by
    have h : (⟪damp (b.A x) (Complex.I*((σ+q.im:ℝ):ℂ)) u,(u:UnitTorusL2)⟫_ℂ).im =
        (σ+q.im)*‖(u:UnitTorusL2)‖^2 := by
      change (⟪b.A x u - (Complex.I*((σ+q.im:ℝ):ℂ)) • (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).im = _
      rw [inner_sub_left,inner_smul_left,inner_self_eq_norm_sq_to_K]
      simp [Complex.sub_im,Complex.mul_im,sample_real b x,← Complex.ofReal_pow]
    rw [zero_mul,zero_add,h,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  finish u := by
    rw [zero_mul,zero_add,line_form b x hp,mul_add,← mul_assoc _ (σ+q.im),
      inv_mul_cancel₀ hs.ne',one_mul]
    exact le_add_of_nonneg_left (by positivity)
  bound := by rw [abs_zero,zero_add,abs_of_pos (inv_pos.mpr hs)]

theorem line_inverse (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ)
    (hη : 0 ≤ η) (hs : 0 < σ + q.im) :
    IsDomainInverse (damp (dual (b.A x) P η σ) q) (lineOp b x P η σ q) :=
  (lineEntrance b x hp hη hs).resolved_spec.1

theorem line_norm (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ)
    (hη : 0 ≤ η) (hs : 0 < σ + q.im) :
    ‖lineOp b x P η σ q‖ ≤ (σ+q.im)⁻¹ :=
  (lineEntrance b x hp hη hs).resolved_spec.2

theorem line_im (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ)
    (hη : 0 ≤ η) (hs : 0 < σ + q.im) (f : UnitTorusL2) :
    (⟪f,lineOp b x P η σ q f⟫_ℂ).im =
      η*‖P (lineOp b x P η σ q f)‖^2 + (σ+q.im)*‖lineOp b x P η σ q f‖^2 := by
  have hi := line_inverse b x hp hη hs
  have h := line_form b x hp η σ q ⟨lineOp b x P η σ q f,hi.inDomain f⟩
  rw [hi.apply_inverse] at h
  exact h

theorem line_measurable (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ)
    (hη : 0 ≤ η) (hs : 0 < σ + q.im) :
    Measurable (fun x => lineOp b x P η σ q) := by
  let V : Op := -(Complex.I*(η:ℂ)) • (P*P) - (Complex.I*(σ:ℂ)) • (1:Op) - q • (1:Op)
  apply b.inverse_measurable V
  intro y
  have he : b.A y + V.toLinearMap.comp UnitTorusDomain.subtype =
      damp (dual (b.A y) P η σ) q := by
    apply LinearMap.ext
    intro u
    simp only [V,damp,dual,heatDamp,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      neg_smul,ContinuousLinearMap.neg_apply]
    abel
  rw [he]
  exact line_inverse b y hp hη hs

/-- A local formula on the resolvent set, including shifts whose real
part is nonzero. The total choice in resolved is used only at points
where the two-sided inverse has been proved to exist. -/
theorem analytic_resolved {A : RealAxis.Hamiltonian} {R : Op}
    (hi : IsDomainInverse (damp A q) R) :
    AnalyticAt ℂ (fun z => resolved (damp A z)) q := by
  let F (z : ℂ) : Op := 1 - (z-q) • R
  have hu : IsUnit (F q) := by simp [F]
  have hf : AnalyticAt ℂ F q :=
    analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).fun_smul analyticAt_const)
  have hr : AnalyticAt ℂ Ring.inverse (F q) := by
    rw [← hu.unit_spec]
    exact analyticAt_inverse hu.unit
  have ha : AnalyticAt ℂ (fun z => R * Ring.inverse (F z)) q :=
    analyticAt_const.mul (hr.comp (f := F) hf)
  apply ha.congr
  have hc : Continuous (fun z : ℂ => ‖z-q‖*‖R‖) :=
    (continuous_id.sub continuous_const).norm.mul continuous_const
  have hs : ∀ᶠ z : ℂ in 𝓝 q, ‖z-q‖*‖R‖ < 1/2 :=
    (hc.tendsto q).eventually (gt_mem_nhds (by simp))
  filter_upwards [hs] with z hz
  have hstep (u : UnitTorusDomain) :
      damp A z u = damp A q u - (z-q) • (u:UnitTorusL2) := by
    simp only [damp,LinearMap.sub_apply,LinearMap.smul_apply,Submodule.subtype_apply,sub_smul]
    abel
  obtain ⟨S,hS,-⟩ := small_shift hi hstep le_rfl hz.le
  have hv : IsUnit (F z) := (Units.oneSub ((z-q) • R)
    ((norm_smul_le _ _).trans_lt (hz.trans (by norm_num)))).isUnit
  have hmul : S * F z = R := by
    apply ContinuousLinearMap.ext
    intro f
    have he := hS.inverse_apply ⟨R f,hi.inDomain f⟩
    rw [hstep,hi.apply_inverse] at he
    exact he
  have hex : ∃ U, IsDomainInverse (damp A z) U := ⟨S,hS⟩
  rw [resolved,dif_pos hex,hex.choose_spec.unique hS,← hmul,mul_assoc,
    Ring.mul_inverse_cancel _ hv,mul_one]

theorem line_analytic (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ)
    (hη : 0 ≤ η) (hs : 0 < σ + q.im) : AnalyticAt ℂ (lineOp b x P η σ) q :=
  analytic_resolved (line_inverse b x hp hη hs)

end Critical.Trajectory.FirstContact

