import Critical.RecordField
import Critical.MaskedLevel
import FixedMass.Invertibility
import FixedMass.PhysicalInverseGaussian

/-!
# Real inverse law at a recorded physical point

A measurable enumeration of the residual spectrum gives a Borel pole
set in the product of the noise space with the independent Gaussian.
Every vertical section is countable. Thus the measurable resolvent is
a genuine two-sided inverse almost surely, without any clipping.
-/
noncomputable section
namespace Critical
open PAM4D FixedMass Readout MeasureTheory Modes ProbabilityTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

namespace Modes.Resolver
variable {Z : Type*} [MeasurableSpace Z] {A : Z → Hamiltonian}
    (d : Resolver A)

def poles (g : ℝ) : Set (Z × ℝ) := ⋃ j, {x | d.energyAt x.1 j - g*x.2 = 0}

theorem measurable_poles (g : ℝ) : MeasurableSet (d.poles g) :=
  MeasurableSet.iUnion fun j => measurableSet_eq_fun
    (((d.mt j).comp measurable_fst).sub (measurable_const.mul measurable_snd)) measurable_const

theorem ae_outside (P : ProbabilityMeasure Z) {g : ℝ} (hg : g ≠ 0) :
    ∀ᵐ x ∂(normalProduct P : Measure (Z × ℝ)), x ∉ d.poles g := by
  letI : NoAtoms (gaussianReal 0 1) := by
    rw [← uvNormalMeasure_eq_gaussian]
    exact normalMeasure_noAtoms
  refine ae_avoid_countable_sections (μ := (P : Measure Z)) (ν := gaussianReal 0 1)
    (d.measurable_poles g) (ae_of_all _ fun z => ?_)
  refine ⟨Set.range (fun j => d.energyAt z j / g),Set.countable_range _,?_⟩
  intro r hr
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hr
  have he : d.energyAt z j - g*r = 0 := hj
  exact ⟨j,(div_eq_iff hg).mpr ((sub_eq_zero.mp he).trans (mul_comm _ _))⟩

theorem inverse_of_outside (g : ℝ) (x : Z × ℝ) (hx : x ∉ d.poles g) :
    IsDomainInverse (shifted A g x) (d.inverse g x) :=
  d.inverse_spec g x ((d.source x.1).basis (Equiv.refl ℕ)) (d.energyAt x.1)
    (d.basis_mem _ (Equiv.refl ℕ)) (d.basis_eig _ (Equiv.refl ℕ))
    (fun j hj => hx (Set.mem_iUnion.mpr ⟨j,hj⟩))

theorem outside_of_inverse {g : ℝ} {x : Z × ℝ} {R : Operator}
    (hR : IsDomainInverse (shifted A g x) R) : x ∉ d.poles g := by
  intro hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
  have he : d.energyAt x.1 j - g*x.2 = 0 := hj
  let v := (d.source x.1).basis (Equiv.refl ℕ)
  let u : UnitTorusDomain := ⟨v j,d.basis_mem _ _ j⟩
  have hu : A x.1 u = (d.energyAt x.1 j:ℂ) • (u : UnitTorusL2) :=
    d.basis_eig _ (Equiv.refl ℕ) j
  have hi := hR.inverse_apply u
  rw [shifted_eig g x u hu,he,Complex.ofReal_zero,zero_smul,map_zero] at hi
  exact v.orthonormal.ne_zero j hi.symm

theorem inverse_of_exists {g : ℝ} {x : Z × ℝ} {R : Operator}
    (hR : IsDomainInverse (shifted A g x) R) :
    IsDomainInverse (shifted A g x) (d.inverse g x) :=
  d.inverse_of_outside g x (d.outside_of_inverse hR)

theorem ae_inverse (P : ProbabilityMeasure Z) {g : ℝ} (hg : g ≠ 0) :
    ∀ᵐ x ∂(normalProduct P : Measure (Z × ℝ)),
      IsDomainInverse (shifted A g x) (d.inverse g x) :=
  (d.ae_outside P hg).mono (d.inverse_of_outside g)

end Modes.Resolver

namespace Record.Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {N L : ℝ} (p : Point N L) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def X (x : Ω × ℝ) : Fourier := kernel16 ((p.sample φ W).resolver.inverse p.g x)

theorem X_measurable : Measurable (p.X φ W) :=
  kernel16_continuous.measurable.comp ((p.sample φ W).resolver.inverse_measurable p.g)

def law : Law := (normalProduct P).map (p.X_measurable φ W).aemeasurable

theorem X_law : (normalProduct P : Measure (Ω × ℝ)).map (p.X φ W) =
    (p.law φ W : Measure Fourier) := rfl

theorem ae_inverse :
    ∀ᵐ x ∂(normalProduct P : Measure (Ω × ℝ)),
      IsDomainInverse (shifted (p.sample φ W).A p.g x) ((p.sample φ W).resolver.inverse p.g x) :=
  (p.sample φ W).resolver.ae_inverse P
    (coupling_ne_zero_of_unit_cutoff p.i.coupling_pos p.i.positive p.i.small)

end Record.Point
end Critical

