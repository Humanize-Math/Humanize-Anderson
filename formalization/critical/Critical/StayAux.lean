import Critical.StayBound
import Critical.StayExterior
import Critical.StayScore

/-! The two dampings in the last step of T:lift. The gap is used only
at the reached endpoint. In particular no terminal spectral count is
required for the scalar test. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Readout RealAxis
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

def dual (B : RealAxis.Hamiltonian) (P : Op) (η σ : ℝ) :=
  damp (heatDamp B P (Complex.I*(η:ℂ))) (Complex.I*(σ:ℂ))

theorem dual_im {B : RealAxis.Hamiltonian} {P A : Op} {η σ : ℝ}
    (hi : IsDomainInverse (dual B P η σ) A)
    (hr : ∀ u : UnitTorusDomain, (⟪B u,(u:UnitTorusL2)⟫_ℂ).im = 0)
    (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ) (f : UnitTorusL2) :
    (⟪f,A f⟫_ℂ).im = η*‖P (A f)‖^2 + σ*‖A f‖^2 := by
  let u : UnitTorusDomain := ⟨A f,hi.inDomain f⟩
  have he : B u - (Complex.I*(η:ℂ)) • P (P (A f)) -
      (Complex.I*(σ:ℂ)) • A f = f := hi.apply_inverse f
  calc
    _ = (⟪B u - (Complex.I*(η:ℂ)) • P (P (A f)) -
        (Complex.I*(σ:ℂ)) • A f,A f⟫_ℂ).im := congrArg (fun v => (⟪v,A f⟫_ℂ).im) he.symm
    _ = _ := by
      have hh : (⟪B u,A f⟫_ℂ).im = 0 := hr u
      rw [inner_sub_left,inner_sub_left,inner_smul_left,inner_smul_left,hp,
        inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
      simp [Complex.sub_im,Complex.mul_im,hh,← Complex.ofReal_pow]

def liftLoss (f : UnitTorusL2) (C S η σ : ℝ) :=
  ‖f‖^2 * (2*(1+C)*S + 2*σ*(C/η)^2) + 2*‖f‖*weight f*S*(C/η)

private theorem pair_diff (A B : Op) (f : UnitTorusL2) :
    ‖⟪f,A f⟫_ℂ - ⟪f,B f⟫_ℂ‖ ≤ ‖f‖^2*‖A-B‖ := by
  rw [← inner_sub_right,← ContinuousLinearMap.sub_apply]
  exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((A-B).le_opNorm _) (norm_nonneg _))).trans_eq (by ring)

theorem weight_nonneg {f : UnitTorusL2} (hf : RealProbe f) : 0 ≤ weight f :=
  (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (coeff_sum hf ∅)

theorem dual_entry {z : Sample} {s : ℝ} (h : HeatData z s)
    (hp : z.P = h.d.halfHeat s) {η C σ : ℝ} {Y X A : Op}
    (hη : 0 < η) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hx : IsDomainInverse (heatDamp z.B z.P (Complex.I*(η:ℂ))) X)
    (hy : IsDomainInverse (damp z.H (Complex.I*(η:ℂ))) Y)
    (ha : IsDomainInverse (dual z.B z.P η σ) A)
    (hX : ‖X‖ ≤ C/η) (hY : ‖Y‖ ≤ η⁻¹) (hs : σ*(C/η) ≤ 1/2)
    {f : UnitTorusL2} (hf : RealProbe f) :
    ‖⟪f,A f⟫_ℂ - ⟪f,Y f⟫_ℂ‖ ≤ liftLoss f C (HeatSymbol.time s) η σ := by
  have he := h.extra_bound hη hσ hC hx hy ha hX hY hs
  have ht := entry_error h.d s hf X
  rw [← hp] at ht
  have hw := weight_nonneg hf
  have hn := HeatSymbol.time_pos s
  have hl := ht.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  let T := z.P * X * z.P
  have hb : ‖⟪f,T f⟫_ℂ - ⟪f,Y f⟫_ℂ‖ ≤ ‖f‖^2*‖Y-T‖ := by
    rw [norm_sub_rev]
    exact pair_diff _ _ _
  have hm := norm_sub_le_norm_sub_add_norm_sub ⟪f,A f⟫_ℂ ⟪f,X f⟫_ℂ ⟪f,Y f⟫_ℂ
  have hx' := norm_sub_le_norm_sub_add_norm_sub ⟪f,X f⟫_ℂ ⟪f,T f⟫_ℂ ⟪f,Y f⟫_ℂ
  unfold liftLoss
  unfold T at hb hx'
  linarith only [hm,hx',pair_diff A X f,hb,hl,mul_le_mul_of_nonneg_left he (sq_nonneg ‖f‖)]

end Critical.Trajectory.FirstContact
