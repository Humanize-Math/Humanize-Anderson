import Critical.Links
import Critical.NodeScales

/-!
# Coupling the mass readout to the real inverse

The spectral exclusion and the damping comparison are carried on one
normal-product probability space. The real inverse on the physical side
is self-adjoint by its diagonal action on the full spectral basis. On
the screened side only reality of the quadratic form is used.
-/

noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

structure Coupled (Y : Type*) [MeasurableSpace Y] {c : ℝ} {s : Schedule c}
    (r : Rates s.budget) (i : ℕ) (μ : Law) where
  a : ℝ
  D : ℝ
  spec : Projected Y μ D r.t a (scale i)
  z : Y × ℝ → RealAxis.Sample
  rate : r.t/2 ≤ a
  budget : 3*D ≤ r.B
  size : 11 ≤ r.B
  my : Measurable (fun ω => kernel16 (z ω).DH)
  mc : Measurable (fun ω => nuc ((z ω).DA - (z ω).DB))
  valid : ∀ ω ∉ spec.interpolated.excluded,
    (z ω).A = spec.model.A ω ∧ RealAxis.Good (z ω) (-Real.log (s.r i)) (r.t*scale i)
  realB : ∀ ω ∉ spec.interpolated.excluded, ∀ f : UnitTorusDomain,
    (⟪(z ω).B f,(f : UnitTorusL2)⟫_ℂ).im = 0
  path : NuclearPath (normalProduct spec.model.p : Measure (Y × ℝ))
    (fun ω => (z ω).DA) (fun ω => (z ω).DB) spec.stages (D*Real.exp (-7*(r.t*scale i)/2))

namespace Coupled

private theorem spectral_adjoint (v : SpectralBasis) (e : ℕ → ℝ) (U : Operator)
    (hd : ∀ i, U (v i) = ((e i : ℂ)⁻¹) • (v i)) : U.adjoint = U := by
  have he (i : ℕ) : U.adjoint (v i) = U (v i) := by
    apply v.repr.injective
    ext j
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
      ContinuousLinearMap.adjoint_inner_right,hd,hd,inner_smul_left,inner_smul_right,
      map_inv₀,Complex.conj_ofReal]
    by_cases hj : j = i
    · rw [hj]
    · rw [v.orthonormal.inner_eq_zero hj,mul_zero,mul_zero]
  ext f : 1
  apply HasSum.unique ((v.hasSum_repr f).mapL U.adjoint)
  apply HasSum.congr_fun ((v.hasSum_repr f).mapL U)
  intro k
  simp only [Function.comp_apply,map_smul,he]

private theorem inverse_adjoint {A : Hamiltonian} {V : Operator} (hV : IsDomainInverse A V)
    (h : ∀ f, (⟪A f,(f : UnitTorusL2)⟫_ℂ).im = 0) : V.adjoint = V := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro w
  have hh := Complex.conj_eq_iff_im.mpr (h ⟨V w,hV.inDomain w⟩)
  rw [hV.apply_inverse] at hh
  change conj ⟪V w,w⟫_ℂ = ⟪V w,w⟫_ℂ
  rw [inner_conj_symm] at hh ⊢
  exact hh.symm

variable {Y : Type*} [MeasurableSpace Y] {c : ℝ} {s : Schedule c}
  {r : Rates s.budget} {i : ℕ} {μ : Law} (x : Coupled Y r i μ)

private theorem time_nonneg : 0 ≤ r.t*scale i := by
  have hb := s.positive.trans s.damping
  have hu : 8*s.β < r.t/2 := r.returnMargin
  exact mul_nonneg (by linarith) (scale_pos i).le

private theorem returned (hlog : Real.log 10 ≤ 4*(r.t*scale i))
    (hradius : 2*(r.t*scale i) ≤ -Real.log (s.r i)) :
    ∃ E : Set (Y × ℝ), MeasurableSet E ∧
      (normalProduct x.spec.model.p : Measure (Y × ℝ)).real E ≤
        2*x.D * Real.exp (-(r.t*scale i)/2) ∧
      ∀ ω ∉ E, RealAxis.Returned (x.z ω) (Real.exp (r.t*scale i))
        (Real.exp (-3*(r.t*scale i))) := by
  refine (RealAxis.realreturn_exp (z := x.z) time_nonneg hlog hradius
    RealAxis.kernel16_bounds.choose_spec.1 RealAxis.kernel16_bounds.choose_spec.2.1
    x.spec.model.measurable x.my x.spec.interpolated.excluded_measurable x.mc
    x.path.integral_end (fun ω => (x.path.nuclear_end ω).nonneg) ?_
    (x.spec.interpolated.excluded_rare x.rate) x.path.tracecomp).1
  intro ω hω
  obtain ⟨he,hg⟩ := x.valid ω hω
  obtain ⟨hx,hn⟩ := x.spec.interpolated.good_spectrum hω
  refine ⟨hg.regular ?_,?_,(x.path.nuclear_end ω).norm_le⟩
  · have hh := hg.dampA
    rw [he] at hh
    exact x.spec.model.shift_gap ω hn _ _ hh
  · intro U hU
    rw [he] at hU
    exact x.spec.model.real_on_gap ω hx hn U hU

/-- The extra spectral exclusion identifies the inverse produced by
real-axis continuation with the kernel used to sample the law. -/
theorem recover (hlog : Real.log 10 ≤ 4*(r.t*scale i))
    (hradius : 2*(r.t*scale i) ≤ -Real.log (s.r i)) :
    ∃ bad : Set (Y × ℝ), MeasurableSet bad ∧
      (normalProduct x.spec.model.p : Measure (Y × ℝ)).real bad ≤
        r.B*Real.exp ((-r.t/2)*scale i) ∧
      ∀ ω ∉ bad, ∃ U V : Operator, x.spec.model.X ω = kernel16 U ∧
        U.adjoint = U ∧ V.adjoint = V ∧ IsDomainInverse (x.z ω).B V ∧
        ‖U-V‖ ≤ r.tolerance i := by
  obtain ⟨E,hm,he,hr⟩ := x.returned hlog hradius
  refine ⟨E ∪ x.spec.interpolated.excluded,hm.union x.spec.interpolated.excluded_measurable,
    ?_,?_⟩
  · refine (measureReal_union_le _ _).trans
      ((add_le_add he (x.spec.interpolated.excluded_rare x.rate)).trans ?_)
    rw [← add_mul,show -r.t/2*scale i = -(r.t*scale i)/2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [x.budget]) (Real.exp_pos _).le
  intro ω hω
  have hv : ω ∉ x.spec.interpolated.excluded := fun hw => hω (Or.inr hw)
  obtain ⟨U,V,hU,hV,_,huv⟩ := hr ω (fun hw => hω (Or.inl hw))
  rw [(x.valid ω hv).1] at hU
  obtain ⟨hc,hg⟩ := x.spec.interpolated.good_spectrum hv
  refine ⟨U,V,x.spec.model.real_on_gap ω hc hg U hU,?_,inverse_adjoint hV (x.realB ω hv),hV,?_⟩
  · apply spectral_adjoint (x.spec.model.v ω.1) (x.spec.model.eigen ω)
    intro k
    have hk : x.spec.model.eigen ω k ≠ 0 :=
      abs_pos.mp ((Real.exp_pos _).trans_le (hg k))
    have hh := hU.inverse_apply ⟨x.spec.model.v ω.1 k,x.spec.model.mem ω.1 k⟩
    rw [x.spec.model.eig,map_smul] at hh
    exact (eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.mpr hk)).mpr hh
  · have ht : 0 ≤ r.t*scale i := time_nonneg
    exact huv.trans (mul_le_mul x.size (Real.exp_le_exp.mpr (by linarith only [ht]))
      (Real.exp_pos _).le r.nonneg)

end Coupled
end Critical.Readout
