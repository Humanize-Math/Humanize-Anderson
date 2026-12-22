import Critical.PhysicalStay
import PAM4D.TorusDysonPositive

/-!
# Escape of a physical resolvent at fixed cutoff

Damping is fixed throughout the mass limit. The resolvent estimate on
the Fourier domain involves the unshifted operator applied to the test.
Density removes this domain restriction at the expense of the uniform
damped norm bound.
-/

noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

/-- A uniformly bounded family of inverses of A+c on the fixed Fourier
domain vanishes strongly when |c| tends to infinity. -/
theorem shift_strong_zero {η : ℝ} (hη : 0 < η)
    (A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2) (R : ℝ → UnitTorusOperator)
    (hR : ∀ c, ‖R c‖ ≤ η⁻¹)
    (hA : ∀ c : ℝ, ∀ g, R c (A g + (c:ℂ) • (g : UnitTorusL2)) = (g : UnitTorusL2))
    (f : UnitTorusL2) :
    Tendsto (fun c : ℝ => R c f) (cocompact ℝ) (𝓝 0) := by
  have hb (c : ℝ) (x : UnitTorusL2) : ‖R c x‖ ≤ η⁻¹ * ‖x‖ :=
    ((R c).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hR c) (norm_nonneg _))
  have hd (g : UnitTorusDomain) :
      Tendsto (fun c : ℝ => R c g) (cocompact ℝ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let C := ‖(g : UnitTorusL2)‖ + η⁻¹ * ‖A g‖
    filter_upwards [(tendsto_norm_cocompact_atTop : Tendsto norm (cocompact ℝ) atTop).eventually
      (eventually_gt_atTop (C/ε))] with c hc
    have hh := hA c g
    rw [map_add,map_smul] at hh
    have h₀ : (c:ℂ) • R c g = (g : UnitTorusL2) - R c (A g) := by
      exact eq_sub_of_add_eq' hh
    have h₁ : ‖c‖ * ‖R c g‖ ≤ C := by
      rw [← Complex.norm_real, ← norm_smul,h₀]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hb _ _))
    rw [dist_zero_right]
    exact lt_of_mul_lt_mul_left (h₁.trans_lt ((div_lt_iff₀ hε).mp hc)) (norm_nonneg _)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp (torusFreeDomain_dense (L := 1) f)
    (η*(ε/2)) (by positivity)
  rw [dist_eq_norm] at hfg
  filter_upwards [Metric.tendsto_nhds.mp (hd ⟨g,hg⟩) (ε/2) (half_pos hε)] with c hc
  change dist (R c g) 0 < ε/2 at hc
  rw [dist_zero_right] at hc ⊢
  have hsmall : ‖R c f - R c g‖ < ε/2 := by
    rw [← map_sub]
    exact (hb c (f-g)).trans_lt ((inv_mul_lt_iff₀ hη).mpr hfg)
  have he := norm_sub_norm_le (R c f) (R c g)
  linarith only [he,hsmall,hc]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) {η : ℝ}

theorem physicalResolvent_cocompact (hη : 0 < η) (f : UnitTorusL2) (y : Ω) :
    Tendsto (fun c : ℝ => fixedMassShiftedInverseVersion 1 zero_lt_one i.strength i.ε
      (c-1) ((η : ℂ)*Complex.I) (φ.sample W i.ε y) f) (cocompact ℝ) (𝓝 0) := by
  let ξ := φ.sample W i.ε y
  let z := (η : ℂ)*Complex.I
  let A := fixedMassShiftedOperator 1 i.strength i.ε (-1) z ξ
  have hr : ∀ x, conj (ξ x) = ξ x := fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε y x)
  have hz : z.im = η := by simp [z]
  have hn : z.im ≠ 0 := hz ▸ hη.ne'
  refine shift_strong_zero hη A (fun c => fixedMassShiftedInverseVersion 1 zero_lt_one
    i.strength i.ε (c-1) z ξ) ?_ ?_ f
  · intro c
    simpa only [hz,abs_of_pos hη] using norm_fixedMassShiftedInverseVersion_le
      1 zero_lt_one i.strength i.ε (c-1) z hn ξ hr
  intro c g
  have he : fixedMassShiftedOperator 1 i.strength i.ε (c-1) z ξ g =
      A g + (c:ℂ) • (g : UnitTorusL2) := by
    simp only [A,fixedMassShiftedOperator,LinearMap.sub_apply,LinearMap.smul_apply,
      fixedMassOperator_apply,Complex.ofReal_sub,Complex.ofReal_neg,sub_smul,neg_smul]
    abel
  rw [← he]
  exact (fixedMassShiftedInverseVersion_isDomainInverse 1 zero_lt_one i.strength i.ε
    (c-1) z hn ξ hr).inverse_apply g

theorem physicalZ_cocompact (hη : 0 < η) (f : UnitTorusL2) (y : Ω) :
    Tendsto (fun c : ℝ => physicalZ φ W i c η f y) (cocompact ℝ) (𝓝 0) := by
  have hh : Continuous (fun x : UnitTorusL2 => ⟪f,x⟫_ℂ) := by fun_prop
  simpa only [Function.comp_def,inner_zero_right,physicalZ] using
    (hh.tendsto (0 : UnitTorusL2)).comp (physicalResolvent_cocompact φ W i hη f y)

end Critical.Trajectory.FirstContact
