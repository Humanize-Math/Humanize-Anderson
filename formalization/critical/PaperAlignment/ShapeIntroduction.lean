import PaperAlignment.ShapeUniversality
import PaperAlignment.VaryMatrixComplete
import PaperAlignment.ShapeTestExtract

/-! A single reference for the universal corrected family, even when the
noise realizations differ. The raw comparison includes every positive order. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Single
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Y : Type*} [MeasurableSpace Y] {Q : ProbabilityMeasure Y}

theorem introduction (ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)) :
    criticalLaw φ V = criticalLaw ψ W ∧
    KernelRecovers (criticalLaw φ V) (decoder ψ W) ∧
    ∀ θ : ℝ,
      Paper.Edition.Conclusions φ V (θ - correction φ) (criticalLaw ψ W θ) ∧
      VaryEndpoint.AllOrders φ V (θ - correction φ) (criticalLaw ψ W θ) := by
  have he := (same_shape φ V W).trans ((universality W ψ).1 φ)
  refine ⟨he,by rw [he]; exact recover_fixed ψ W,?_⟩
  intro θ
  rw [← he]
  exact ⟨at_parameter θ, VaryEndpoint.full_limit φ V (θ - correction φ)⟩

theorem universal_test (ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (θ m : ℝ) (η : Law) :
    Tendsto (fun ε => Paper.BL.ld (atCutoff φ V (θ-correction φ) m ε) η)
      (𝓝[>] 0) (𝓝 0) ↔ η = criticalLaw ψ W θ m := by
  rw [← (introduction.{_,_,0,0} ψ W φ V).1]
  exact characteristic (family φ V _).windowLimit m η

theorem universal_extraction (ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)) (θ : ℝ) :
    ∃ (R : ProbabilityMeasure (ℕ → ℝ))
      (U : WhiteNoiseLaw (volume : Measure UnitTorus) (R : Measure (ℕ → ℝ)))
      (q : Trajectory.Chart) (b : ℝ), 0 < b ∧
        Nonempty (q.FixedObservations φ U (θ-correction φ) b) ∧
        0 < q.rate ∧ TestExtraction φ (Seed.copy U 0) q (θ-correction φ) (criticalLaw ψ W θ) := by
  rw [← (introduction.{_,_,0,0} ψ W φ V).1]
  exact extracted_tests φ V (θ-correction φ)

theorem raw_joint (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)) (u v m n : ℝ) :
    (laws φ W u m = laws ψ V v n ↔ u + correction φ = v + correction ψ ∧ m = n) ∧
    ((u + correction φ,m) ≠ (v + correction ψ,n) →
      (laws φ W u m : Measure Fourier) ⟂ₘ (laws ψ V v n : Measure Fourier)) ∧
    ∀ t : ℝ, 0 < t →
      (orderLaw t (laws φ W u m) = orderLaw t (laws ψ V v n) ↔
        u + correction φ = v + correction ψ ∧ m = n) ∧
      ((u + correction φ,m) ≠ (v + correction ψ,n) →
        (orderLaw t (laws φ W u m) : Measure Fourier) ⟂ₘ
        (orderLaw t (laws ψ V v n) : Measure Fourier)) := by
  have hp := (universality W ψ).2.2 φ ψ (u + correction φ) m (v + correction ψ) n
  rw [same_shape ψ W V] at hp
  simpa only [criticalLaw, corrected, add_sub_cancel_right] using hp

end Critical.Shape
end
