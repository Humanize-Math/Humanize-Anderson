import PaperAlignment.ShapeReadOrder
import PaperAlignment.WaveCancelRow
import PaperAlignment.WaveAnchorShifted

/-! The two physical measurements close the clock, with no concentration input.
Only universality at equal corrected coupling uses matrix and matching hypotheses. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

open Single Trajectory.Chart
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {Y : Type*} [MeasurableSpace Y]
  {Q : ProbabilityMeasure Y}
  {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)}

open Shield.Alarm.Selection

theorem interior_clocks {Z : Type} [MeasurableSpace Z] {Q' : ProbabilityMeasure Z}
    (φ : UnitTorusMollifier)
    (U : WhiteNoiseLaw (volume : Measure UnitTorus) (Q' : Measure Z))
    [StandardBorelSpace Z] [Nonempty Z] : InteriorClocks φ U :=
  InteriorClocks.of_measurements (fun _ _ a => a.kinetic_shift)
    (fun _ _ a => a.variance_shift)

theorem concentration (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (θ m : ℝ) :
    Waves.Accurate (criticalLaw φ W θ m) θ := by
  obtain ⟨Q,⟨U⟩⟩ := countable_white_noise W
  exact (interior_clocks φ U).noise_transfer W θ m

theorem recover_fixed (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    KernelRecovers (criticalLaw φ W) (decoder φ W) :=
  recover_both (concentration φ W)

theorem different_u_singular {u v : ℝ} (hu : u ≠ v) (m n : ℝ) :
    (laws φ W u m : Measure Fourier) ⟂ₘ (laws φ W v n : Measure Fourier) :=
  different_u (concentration φ W) hu m n

theorem different_u_orders {u v : ℝ} (hu : u ≠ v) (m n : ℝ) {t : ℝ} (ht : 0 < t) :
    (orderLaw t (laws φ W u m) : Measure Fourier) ⟂ₘ
    (orderLaw t (laws φ W v n) : Measure Fourier) :=
  order_joint (recover_fixed φ W) (fun he => hu (Prod.mk.inj he).1) ht

theorem fixed_joint (θ m θ' m' : ℝ) :
    (criticalLaw φ W θ m = criticalLaw φ W θ' m' ↔ θ = θ' ∧ m = m') ∧
    ((θ,m) ≠ (θ',m') →
      (criticalLaw φ W θ m : Measure Fourier) ⟂ₘ (criticalLaw φ W θ' m' : Measure Fourier)) ∧
    ∀ t : ℝ, 0 < t →
      (orderLaw t (criticalLaw φ W θ m) = orderLaw t (criticalLaw φ W θ' m') ↔
        θ = θ' ∧ m = m') ∧
      ((θ,m) ≠ (θ',m') → (orderLaw t (criticalLaw φ W θ m) : Measure Fourier) ⟂ₘ
        (orderLaw t (criticalLaw φ W θ' m') : Measure Fourier)) := by
  have h := recover_fixed φ W
  exact ⟨Waves.equal_iff h.1 θ m θ' m',fun hne => h.2.1 hne,fun t ht =>
    ⟨Waves.equal_iff (h.2.2.1 t ht).1 θ m θ' m',fun hne => (h.2.2.1 t ht).2 hne⟩⟩

theorem corrected_separation {θ θ' : ℝ} (h : θ ≠ θ') (m m' : ℝ) :
    ((criticalLaw φ W θ m : Measure Fourier) ⟂ₘ (criticalLaw ψ V θ' m' : Measure Fourier)) ∧
    ∀ t : ℝ, 0 < t →
      (orderLaw t (criticalLaw φ W θ m) : Measure Fourier) ⟂ₘ
      (orderLaw t (criticalLaw ψ V θ' m') : Measure Fourier) :=
  ⟨Waves.coupling_singular (concentration φ W θ m) (concentration ψ V θ' m') h,
   fun _ ht => separate_orders (concentration φ W θ m) (concentration ψ V θ' m') h ht⟩

theorem all_shapes
    (hl : ∀ θ, VaryEndpoint.Limit ψ W (θ-correction ψ) (criticalLaw ψ W θ))
    (hp : ∀ φ θ, Comparison φ ψ W (θ-correction φ) (θ-correction ψ)) :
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
          (orderLaw t (criticalLaw χ W θ' m') : Measure Fourier)) :=
  corrected_families hl hp (concentration ψ W)

end Critical.Shape
