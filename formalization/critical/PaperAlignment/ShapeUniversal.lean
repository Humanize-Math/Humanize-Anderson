import PaperAlignment.ShapeCanonical
import PaperAlignment.WaveRecovery

/-! Part II §§17–19. The two comparison hypotheses are required only
for a single reference shape. The two concentration bounds for that
shape use explicit, continuous functions, with no law in the probes.
All four inputs are kept visible. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open Single
variable {Y : Type*} [MeasurableSpace Y]
  {Q : ProbabilityMeasure Y} {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)}

def decoder (ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :=
  decode (criticalLaw ψ W) Waves.theta massReadout

theorem decoder_borel : Measurable (decoder ψ W) :=
  measurable_decode (fun j k => (Waves.theta_continuous j k).measurable)
    (fun j k => (massReadout_continuous j k).measurable)
    (fun j k => (mass_calibration (family ψ W) (correction ψ) j k).measurable)

theorem read_coupling {u v m n : ℝ}
    (hu : Waves.Accurate (laws φ V u m) (u+correction φ))
    (hv : Waves.Accurate (laws ψ W v n) (v+correction ψ)) :
    (laws φ V u m = laws ψ W v n → u+correction φ = v+correction ψ) ∧
    (u+correction φ ≠ v+correction ψ →
       (laws φ V u m : Measure Fourier) ⟂ₘ (laws ψ W v n : Measure Fourier)) :=
  ⟨Waves.coupling_unique hu hv,Waves.coupling_singular hu hv⟩

theorem one_shape
    (hc : ∀ θ m, Waves.Accurate (criticalLaw ψ W θ m) θ)
    (hm : ∀ θ m, ∀ᶠ j in atTop, MassRate (criticalLaw ψ W θ m) j) :
    KernelRecovers (criticalLaw ψ W) (decoder ψ W) :=
  recover (family ψ W) (fun j k => (Waves.theta_continuous j k).measurable) hc hm

theorem different_u
    (hc : ∀ θ m, Waves.Accurate (criticalLaw ψ W θ m) θ)
    {u v : ℝ} (h : u ≠ v) (m n : ℝ) :
    (laws ψ W u m : Measure Fourier) ⟂ₘ (laws ψ W v n : Measure Fourier) := by
  have hh (a b : ℝ) : Waves.Accurate (laws ψ W a b) (a + correction ψ) := by
    simpa only [criticalLaw,corrected,add_sub_cancel_right] using hc (a+correction ψ) b
  exact Waves.coupling_singular (hh u m) (hh v n) (fun he => h (add_right_cancel he))

theorem universal
    (hl : ∀ θ, VaryEndpoint.Limit ψ W (θ-correction ψ) (criticalLaw ψ W θ))
    (hp : ∀ φ θ, Comparison φ ψ W (θ-correction φ) (θ-correction ψ))
    (hc : ∀ θ m, Waves.Accurate (criticalLaw ψ W θ m) θ)
    (hm : ∀ θ m, ∀ᶠ j in atTop, MassRate (criticalLaw ψ W θ m) j) :
    (∀ φ, criticalLaw φ W = criticalLaw ψ W) ∧
    (∀ φ, KernelRecovers (criticalLaw φ W) (decoder ψ W)) ∧
    ∀ (φ χ : UnitTorusMollifier) (θ m θ' m' : ℝ),
      (criticalLaw φ W θ m = criticalLaw χ W θ' m' ↔ θ = θ' ∧ m = m') ∧
      ((θ,m) ≠ (θ',m') →
        (criticalLaw φ W θ m : Measure Fourier) ⟂ₘ (criticalLaw χ W θ' m' : Measure Fourier)) ∧
      ∀ t : ℝ, 0 < t →
        (orderLaw t (criticalLaw φ W θ m) = orderLaw t (criticalLaw χ W θ' m') ↔
          θ = θ' ∧ m = m') ∧
        ((θ,m) ≠ (θ',m') → (orderLaw t (criticalLaw φ W θ m) : Measure Fourier) ⟂ₘ
          (orderLaw t (criticalLaw χ W θ' m') : Measure Fourier)) := by
  have h (φ : UnitTorusMollifier) : criticalLaw φ W = criticalLaw ψ W :=
    funext fun θ => compare_shapes (hl θ) (hp φ θ)
  have he := one_shape hc hm
  refine ⟨h,fun φ => by rw [h φ]; exact he,?_⟩
  intro φ χ θ m θ' m'
  rw [h φ,h χ]
  refine ⟨Waves.equal_iff he.1 _ _ _ _,fun hne => he.2.1 hne,?_⟩
  intro t ht
  have hh := he.2.2.1 t ht
  exact ⟨Waves.equal_iff hh.1 _ _ _ _,fun hne => hh.2 hne⟩

end Critical.Shape
