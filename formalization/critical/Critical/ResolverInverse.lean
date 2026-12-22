import Critical.Resolver
import Critical.RandomKinetic
import FixedMass.PhysicalInverseSpectrum

/-!
# Returning a compact shifted inverse to the real axis

No scalar principal symbol is required. The source inverse is compact
and positive at its sample-dependent shift. In particular the bounded
factor is self-adjoint at every real displacement.
-/
noncomputable section
namespace Critical.Modes.Resolver
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

variable {Z : Type*} [MeasurableSpace Z] {A : Z → Hamiltonian}
    (d : Resolver A)

/-- Take the product with the inverse on the open unit set before
passing to Borel functions. Only the complex parameter needs a countable
base in the product with the operator space. -/
private theorem joint_measurable :
    Measurable (fun z : ℂ × Operator => z.2 * Ring.inverse (1 - z.1 • z.2)) := by
  classical
  let F (z : ℂ × Operator) : Operator := 1 - z.1 • z.2
  let S := F ⁻¹' {T | IsUnit T}
  let J (z : ℂ × Operator) := z.2 * Ring.inverse (F z)
  have hf : Continuous F := continuous_const.sub (continuous_fst.smul continuous_snd)
  have hs : IsOpen S := (Units.isOpen (R := Operator)).preimage hf
  have hi : ContinuousOn (Ring.inverse : Operator → Operator) {T | IsUnit T} := by
    intro T hT
    obtain ⟨u,rfl⟩ := hT
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have hj : ContinuousOn J S :=
    continuous_snd.continuousOn.mul (hi.comp hf.continuousOn (fun _ hz => hz))
  have hm := hj.measurable_piecewise (g := fun _ => (0:Operator))
    continuousOn_const hs.measurableSet
  have he : S.piecewise J (fun _ => 0) = J := by
    funext z
    by_cases hz : z ∈ S
    · exact Set.piecewise_eq_of_mem S _ _ hz
    · have h : ¬ IsUnit (F z) := hz
      rw [Set.piecewise_eq_of_not_mem S _ _ hz]
      change 0 = z.2 * Ring.inverse (F z)
      rw [Ring.inverse_non_unit _ h,mul_zero]
  rw [he] at hm
  exact hm

def inverse (g : ℝ) (x : Z × ℝ) : Operator :=
  d.R x.1 * Ring.inverse (1 - ((d.shift x.1 + g*x.2 : ℝ):ℂ) • d.R x.1)

def damped (σ : ℝ) (z : Z) : Operator :=
  d.R z * Ring.inverse (1 - ((d.shift z:ℂ) + Complex.I*(σ:ℂ)) • d.R z)

theorem inverse_measurable (g : ℝ) : Measurable (d.inverse g) := by
  have hs : Measurable (fun z : Z × ℝ => d.shift z.1 + g*z.2) :=
    (d.ms.comp measurable_fst).add (measurable_const.mul measurable_snd)
  exact joint_measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hs).prodMk (d.mr.comp measurable_fst))

theorem damped_measurable (σ : ℝ) : Measurable (d.damped σ) := by
  have hs : Measurable (fun z : Z => (d.shift z:ℂ) + Complex.I*(σ:ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp d.ms).add measurable_const
  exact joint_measurable.comp (hs.prodMk d.mr)

private def reference (z : Z) : Hamiltonian :=
  A z + ((d.shift z:ℂ) • (1:Operator)).toLinearMap.comp UnitTorusDomain.subtype

private def factor (z : Z) (q : ℂ) : Operator := 1 - ((d.shift z:ℂ)+q) • d.R z

private theorem factor_apply (z : Z) (q : ℂ) (u : UnitTorusDomain) :
    d.factor z q (d.reference z u) = (A z - q • UnitTorusDomain.subtype) u := by
  change d.reference z u - ((d.shift z:ℂ)+q) • d.R z (d.reference z u) = _
  have h : IsDomainInverse (d.reference z) (d.R z) := d.eqn z
  rw [h.inverse_apply,add_smul]
  change A z u + (d.shift z:ℂ) • (u:UnitTorusL2) -
    ((d.shift z:ℂ) • (u:UnitTorusL2) + q • (u:UnitTorusL2)) = A z u - q • (u:UnitTorusL2)
  abel

private theorem factor_adjoint (z : Z) (q : ℂ) (u v : UnitTorusL2) :
    ⟪d.factor z (conj q) u,v⟫_ℂ = ⟪u,d.factor z q v⟫_ℂ := by
  have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (d.source z).positive.isSelfAdjoint).apply_clm u v
  simp only [factor,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,map_add,Complex.conj_ofReal,starRingEnd_self_apply,h]

private theorem factor_unit (z : Z) (q : ℂ) (v : HilbertBasis ℕ ℂ UnitTorusL2) (t : ℕ → ℝ)
    (mem : ∀ j, v j ∈ UnitTorusDomain)
    (eig : ∀ j, A z ⟨v j,mem j⟩ = (t j:ℂ) • v j)
    (hn : ∀ j, (t j:ℂ) - q ≠ 0) : IsUnit (d.factor z q) := by
  have hr (s : ℂ) (j : ℕ) (hs : (t j:ℂ)-s ≠ 0) : ∃ f, d.factor z s f = v j := by
    let u : UnitTorusDomain := ⟨v j,mem j⟩
    refine ⟨((t j:ℂ)-s)⁻¹ • d.reference z u,?_⟩
    rw [map_smul,d.factor_apply]
    change ((t j:ℂ)-s)⁻¹ • (A z ⟨v j,mem j⟩ - s • v j) = v j
    rw [eig,← sub_smul,inv_smul_smul₀ hs]
  have hi : Function.Injective (d.factor z q) := by
    intro a b hab
    apply v.repr.injective
    ext j
    have hc : (t j:ℂ) - conj q ≠ 0 := by
      intro h
      have hh := congrArg (starRingEnd ℂ) h
      rw [map_sub,Complex.conj_ofReal,starRingEnd_self_apply,map_zero] at hh
      exact hn j hh
    obtain ⟨f,hf⟩ := hr _ j hc
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
      ← hf,d.factor_adjoint,d.factor_adjoint,hab]
  have hd : (LinearMap.range (d.factor z q).toLinearMap).topologicalClosure = ⊤ := by
    rw [eq_top_iff,← v.dense_span]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hr _ j (hn j)
  have hc : IsCompactOperator (-(((d.shift z:ℂ)+q) • d.R z)) :=
    ((d.source z).compact.smul ((d.shift z:ℂ)+q)).neg
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  refine (d.factor z q).bijective_iff_dense_range_and_antilipschitz.mpr ⟨hd,?_⟩
  rw [factor,sub_eq_add_neg] at hi ⊢
  exact identity_add_compact_antilipschitz _ hc hi

/-- A common complex spectral parameter covers both the real shift and
the imaginary damping. No additional symmetry hypothesis on A is needed. -/
theorem complex_spec (z : Z) (q : ℂ) (v : HilbertBasis ℕ ℂ UnitTorusL2) (t : ℕ → ℝ)
    (mem : ∀ j, v j ∈ UnitTorusDomain)
    (eig : ∀ j, A z ⟨v j,mem j⟩ = (t j:ℂ) • v j)
    (hn : ∀ j, (t j:ℂ) - q ≠ 0) :
    IsDomainInverse (A z - q • UnitTorusDomain.subtype)
      (d.R z * Ring.inverse (1 - ((d.shift z:ℂ)+q) • d.R z)) := by
  let B := d.factor z q
  have hu : IsUnit B := d.factor_unit z q v t mem eig hn
  have hi : IsDomainInverse (d.reference z) (d.R z) := d.eqn z
  change IsDomainInverse _ (d.R z * Ring.inverse B)
  refine ⟨fun f => hi.inDomain (Ring.inverse B f),?_,?_⟩
  · intro f
    change (A z - q • UnitTorusDomain.subtype) ⟨d.R z (Ring.inverse B f),hi.inDomain _⟩ = f
    rw [← d.factor_apply z q,hi.apply_inverse]
    exact congrArg (fun S : Operator => S f) (Ring.mul_inverse_cancel B hu)
  · intro u
    rw [← d.factor_apply z q]
    change d.R z ((Ring.inverse B * B) (d.reference z u)) = (u:UnitTorusL2)
    rw [Ring.inverse_mul_cancel B hu]
    exact hi.inverse_apply u

theorem inverse_spec (g : ℝ) (x : Z × ℝ) (v : HilbertBasis ℕ ℂ UnitTorusL2) (t : ℕ → ℝ)
    (mem : ∀ j, v j ∈ UnitTorusDomain)
    (eig : ∀ j, A x.1 ⟨v j,mem j⟩ = (t j:ℂ) • v j)
    (hn : ∀ j, t j - g*x.2 ≠ 0) :
    IsDomainInverse (shifted A g x) (d.inverse g x) := by
  rw [inverse,Complex.ofReal_add]
  exact d.complex_spec x.1 ((g*x.2:ℝ):ℂ) v t mem eig
    (fun j => by rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (hn j))

theorem damped_spec (σ : ℝ) (hσ : 0 < σ) (z : Z)
    (v : HilbertBasis ℕ ℂ UnitTorusL2) (t : ℕ → ℝ)
    (mem : ∀ j, v j ∈ UnitTorusDomain)
    (eig : ∀ j, A z ⟨v j,mem j⟩ = (t j:ℂ) • v j) :
    IsDomainInverse (A z - (Complex.I*(σ:ℂ)) • UnitTorusDomain.subtype)
      (d.damped σ z) := by
  refine d.complex_spec z _ v t mem eig ?_
  intro j hj
  have he := congrArg Complex.im hj
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.zero_im] at he
  linarith

end Critical.Modes.Resolver
