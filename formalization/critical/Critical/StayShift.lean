import Critical.StayAux

/-! The two endpoint resolvents suffice for the shifted contour.
The advanced resolvent on the left has the same diagonal imaginary
part up to sign. This avoids differentiating any masking decision. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Readout RealAxis RecordContour
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

def hol (z : ℂ) := (1 - Complex.I*z)⁻¹

theorem denom (z : ℂ) : 1 + z.im ≤ ‖1 - Complex.I*z‖ := by
  simpa [sub_eq_add_neg] using Complex.re_le_norm (1 - Complex.I*z)

theorem hol_norm {z : ℂ} (h : 0 ≤ z.im) : ‖hol z‖ ≤ 1 := by
  rw [hol,norm_inv]
  exact inv_le_one_of_one_le₀ ((le_add_of_nonneg_right h).trans (denom _))

private theorem hol_le {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im)
    {B : ℝ} (hb : 0 ≤ B) (he : ‖z-w‖ ≤ B*(z.im+w.im)) :
    ‖hol z - hol w‖ ≤ B := by
  let c := 1 - Complex.I*z
  let d := 1 - Complex.I*w
  have hc : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) (denom z)
  have hd : 0 < ‖d‖ := lt_of_lt_of_le (by positivity) (denom w)
  have hn := norm_pos_iff.mp hc
  have hm := norm_pos_iff.mp hd
  change ‖c⁻¹-d⁻¹‖ ≤ B
  rw [show c⁻¹-d⁻¹ = (d-c)/(c*d) by field_simp, norm_div,norm_mul,div_le_iff₀ (by positivity),
    show d-c = Complex.I*(z-w) by dsimp [c,d]; ring,norm_mul,Complex.norm_I,one_mul]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hb)
  refine le_trans ?_ (mul_le_mul (denom z) (denom w) (by positivity) hc.le)
  nlinarith only [mul_nonneg hz hw]

variable {Ω : Type*} [MeasurableSpace Ω] {b : Modes.Sample Ω} {x : Ω}
  {q : ℂ} {U V A P : Op} {η σ : ℝ}

private theorem duality_eq
    (hu : IsDomainInverse (damp (b.A x) (conj q)) U)
    (f : UnitTorusL2) (v : UnitTorusDomain) :
    ⟪f,(v:UnitTorusL2)⟫_ℂ = ⟪U f,damp (b.A x) q v⟫_ℂ := by
  let u : UnitTorusDomain := ⟨U f,hu.inDomain f⟩
  have he : b.A x u - (conj q) • U f = f := hu.apply_inverse f
  calc
    _ = ⟪b.A x u - (conj q) • U f,(v:UnitTorusL2)⟫_ℂ :=
      congrArg (fun w => ⟪w,(v:UnitTorusL2)⟫_ℂ) he.symm
    _ = _ := by
      change _ = ⟪U f,b.A x v - q • (v:UnitTorusL2)⟫_ℂ
      rw [inner_sub_left,inner_smul_left,starRingEnd_self_apply,b.symmetric x,
        inner_sub_right,inner_smul_right]

theorem shifted_hol (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hq : 0 < q.im)
    (hp : ∀ u, ‖P u‖ ≤ ‖u‖)
    (hu : IsDomainInverse (damp (b.A x) (conj q)) U)
    (hv : IsDomainInverse (damp (b.A x) q) V)
    (ha : IsDomainInverse (damp (dual (b.A x) P η σ) q) A)
    (f : UnitTorusL2) (hi : q.im*‖A f‖^2 ≤ (⟪f,A f⟫_ℂ).im) :
    ‖hol ⟪f,V f⟫_ℂ - hol ⟪f,A f⟫_ℂ‖ ≤ (η+σ)/q.im := by
  have he : ⟪f,V f⟫_ℂ = ⟪U f,f⟫_ℂ := by
    have hh := duality_eq hu f ⟨V f,hv.inDomain f⟩
    rwa [hv.apply_inverse] at hh
  have hj : (⟪f,V f⟫_ℂ).im = q.im*‖U f‖^2 := by
    rw [he,← inner_conj_symm,Complex.conj_im,inner_im hu,Complex.conj_im,neg_mul,neg_neg]
  refine hol_le (by rw [hj]; positivity) ((mul_nonneg hq.le (sq_nonneg _)).trans hi)
    (by positivity) ?_
  let v : UnitTorusDomain := ⟨A f,ha.inDomain f⟩
  let E := (Complex.I*(η:ℂ)) • P (P (A f)) + (Complex.I*(σ:ℂ)) • A f
  have hE : damp (b.A x) q v = f + E := by
    have hx : b.A x v - (Complex.I*(η:ℂ)) • P (P (A f)) -
        (Complex.I*(σ:ℂ)) • A f - q • A f = f := ha.apply_inverse f
    change b.A x v - q • A f = _
    unfold E
    conv_rhs => lhs; rw [← hx]
    abel
  have ht : ⟪f,A f⟫_ℂ = ⟪U f,f⟫_ℂ + ⟪U f,E⟫_ℂ := by
    have ht := duality_eq hu f v
    rwa [hE,inner_add_right] at ht
  have hm : ‖E‖ ≤ (η+σ)*‖A f‖ := by
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,HeatData.norm_shift hη]
      exact mul_le_mul_of_nonneg_left ((hp _).trans (hp _)) hη
    · rw [norm_smul,HeatData.norm_shift hσ]
  rw [hj]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) (by positivity))
  rw [ht,he,sub_add_cancel_left,norm_neg,← mul_add,← mul_assoc,div_mul_cancel₀ _ hq.ne']
  refine (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖U f‖-‖A f‖)]) (by positivity)

end Critical.Trajectory.FirstContact
