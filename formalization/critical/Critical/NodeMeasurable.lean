import Critical.FreeReference
import FixedMass.PhysicalLocalAnalyticMeasurable
import FixedMass.ScreeningRayleigh

/-!
# Measurable entries of the damped grid in §14

The constant principal coefficient allows all samples to use the same
free inverse. Strong measurability on each input vector suffices for the
bounded part, even when no deterministic norm bound is available.
-/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory TopologicalSpace
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

structure RandomPrincipal {Ω : Type*} [MeasurableSpace Ω] (A : Ω → Hamiltonian) where
  c : ℝ
  pos : 0 < c
  V : Ω → Operator
  measurable_apply : ∀ u, Measurable (fun ω => V ω u)
  lowerOrder : ∀ ω u, A ω u = (c:ℂ) • bareDomainOperator 1 u + V ω (u:UnitTorusL2)

namespace RandomPrincipal
variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Hamiltonian}

def principal (a : RandomPrincipal A) (ω : Ω) : Principal (A ω) where
  c := a.c
  pos := a.pos
  V := a.V ω
  lowerOrder := a.lowerOrder ω

def add (a : RandomPrincipal A) (B : Operator) :
    RandomPrincipal (fun ω => A ω + B.toLinearMap.comp UnitTorusDomain.subtype) where
  c := a.c
  pos := a.pos
  V := fun ω => a.V ω + B
  measurable_apply u := (a.measurable_apply u).add_const (B u)
  lowerOrder ω := ((a.principal ω).add B).lowerOrder

/-- Countably many tests on L² suffice to measure the operator norm. -/
theorem measurable_norm (V : Ω → Operator) (hV : ∀ u, Measurable (fun ω => V ω u)) :
    Measurable (fun ω => ‖V ω‖) := by
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let d := denseSeq UnitTorusL2
  apply measurable_of_Iic
  intro r
  by_cases hr : 0 ≤ r
  · have he : (fun ω => ‖V ω‖) ⁻¹' Set.Iic r =
        ⋂ j, {ω | ‖V ω (d j)‖ ≤ r * ‖d j‖} := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_iInter,Set.mem_setOf_eq]
      constructor
      · intro h j
        exact ((V ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      · intro h
        apply ContinuousLinearMap.opNorm_le_bound _ hr
        intro u
        exact (denseRange_denseSeq UnitTorusL2).induction_on
          (p := fun v => ‖V ω v‖ ≤ r * ‖v‖) u
          (isClosed_le (V ω).continuous.norm (continuous_const.mul continuous_norm)) h
    rw [he]
    exact MeasurableSet.iInter fun j => measurableSet_le (hV (d j)).norm measurable_const
  · have he : (fun ω => ‖V ω‖) ⁻¹' Set.Iic r = ∅ := by
      ext ω
      change ‖V ω‖ ≤ r ↔ False
      exact iff_false_intro fun h => hr ((norm_nonneg _).trans h)
    rw [he]
    exact MeasurableSet.empty

/-- Agreement with the compact Fourier factorization from FixedMass.
Invertibility of the bounded factor follows from the supplied two-sided
inverse on the Fourier domain. -/
private theorem inverse_eq {V R : Operator}
    (hi : IsDomainInverse (boundedPerturbedDomainOperator 1 V) R) :
    R = boundedPerturbedDomainInverse 1 zero_lt_one V := by
  let G := bareGreen 1 zero_lt_one
  let B : Operator := 1 + V * G
  let T := boundedPerturbedDomainOperator 1 V
  have hg := bareGreen_isDomainInverse 1 zero_lt_one
  have hf (u : UnitTorusL2) : B u = T ⟨G u,hg.inDomain u⟩ := by
    unfold T G
    rw [boundedPerturbedDomainOperator_apply,hg.apply_inverse]
    rfl
  have he (u : UnitTorusL2) : R (B u) = G u := by
    rw [hf]
    exact hi.inverse_apply _
  have hu : IsUnit B := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · intro u v huv
      have h : (⟨G u,hg.inDomain u⟩ : UnitTorusDomain) = ⟨G v,hg.inDomain v⟩ :=
        Subtype.ext ((he u).symm.trans ((congrArg R huv).trans (he v)))
      exact (hg.apply_inverse u).symm.trans
        ((congrArg (bareDomainOperator 1) h).trans (hg.apply_inverse v))
    · intro f
      let u : UnitTorusDomain := ⟨R f,hi.inDomain f⟩
      refine ⟨bareDomainOperator 1 u,?_⟩
      rw [hf]
      exact (congrArg T (Subtype.ext (hg.inverse_apply u))).trans (hi.apply_inverse f)
  have h : R * B = G := ContinuousLinearMap.ext he
  change R = G * Ring.inverse B
  rw [← h,mul_assoc,Ring.mul_inverse_cancel B hu,mul_one]

/-- The entire inverse is Borel in operator norm on any family where it
exists. The bounded perturbation itself need only be measurable on vectors. -/
theorem inverse_measurable {R : Ω → Operator} (a : RandomPrincipal A)
    (hi : ∀ ω, IsDomainInverse (A ω) (R ω)) : Measurable R := by
  let c : ℂ := a.c
  let V (ω : Ω) := c⁻¹ • a.V ω
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr a.pos.ne'
  have hm (u : UnitTorusL2) : Measurable (fun ω => V ω u) := by
    have hs : Continuous (fun v : UnitTorusL2 => c⁻¹ • v) := continuous_const.smul continuous_id
    exact hs.measurable.comp (a.measurable_apply u)
  have hb := measurable_boundedPerturbedDomainInverse_of_apply_envelope
    1 zero_lt_one V (fun ω => ‖V ω‖) (measurable_norm V hm) (fun _ => le_rfl) hm
  have eq (ω : Ω) : c⁻¹ • A ω = boundedPerturbedDomainOperator 1 (V ω) := by
    apply LinearMap.ext
    intro u
    rw [LinearMap.smul_apply,a.lowerOrder,smul_add,inv_smul_smul₀ hc]
    rfl
  have he : R = fun ω => c⁻¹ • boundedPerturbedDomainInverse 1 zero_lt_one (V ω) := by
    funext ω
    have h := scaled_inverse (hi ω) (inv_ne_zero hc)
    rw [eq, inv_inv] at h
    rw [← inverse_eq h, inv_smul_smul₀ hc]
  have hs : Continuous (fun T : Operator => c⁻¹ • T) := continuous_const.smul continuous_id
  rw [he]
  exact hs.measurable.comp hb

theorem measurable {p : Data} {h : ℝ} {j k : ℕ} (a : RandomPrincipal A)
    (hi : ∀ ω, IsDomainInverse (grid p h (A ω) j k) (nodes p h A j k ω)) :
    Measurable (fun ω => entry p.e (nodes p h A j k ω)) := by
  have hr : Measurable (nodes p h A j k) :=
    (a.add (p.P * p.W j * p.P + (k:ℂ) • scalarStep h)).inverse_measurable hi
  exact Complex.continuous_re.measurable.comp
    ((innerSL ℂ p.e).measurable.comp (hr.apply_continuousLinearMap p.e))

end RandomPrincipal
end Critical.Readout
