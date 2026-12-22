import Critical.RecordBand
import Critical.DampedRun

/-! The two real measurements and all positive dampings start on
one copy of the resampled physical field. -/
noncomputable section
namespace Critical.Record.Band
open PAM4D FixedMass Readout MeasureTheory Filter Modes ShortTest
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N B ξ a : ℝ} (b : Band φ W N B ξ a)

def path {σ H : ℝ} {m : ℕ} (q : b.layers.Prefix σ m H) :
    NuclearPath (normalProduct P : Measure (Ω × ℝ)) (b.layers.start σ 0)
      (b.layers.start σ m) b.spec.stages H := by
  let d := b.p.sample φ W
  exact q.path (fun x => d.basis x.1) (fun x j => d.energy x.1 j - b.p.g*x.2)
    (fun x => d.mem x.1) (fun x j => shifted_eig b.p.g x _ (d.eig x.1 j))

theorem damped (σ : ℝ) (hs : 0 < σ) (ω : Ω × ℝ)
    (hω : ω ∉ b.spec.interpolated.excluded) :
    IsDomainInverse (RealAxis.damp (b.spec.model.A ω) (Complex.I*(σ:ℂ)))
      (b.layers.start σ 0 ω) := by
  rw [← b.initial ω hω]
  exact (b.layers.layer 0).start.atDamping_spec σ hs ω

def R (ω : Ω × ℝ) : Operator := (b.p.sample φ W).resolver.inverse b.p.g ω

theorem real (ω : Ω × ℝ) (hω : ω ∉ b.spec.interpolated.excluded) :
    IsDomainInverse (b.spec.model.A ω) (b.R ω) := by
  let d := b.p.sample φ W
  have h := b.spec.interpolated.good_spectrum hω
  exact d.resolver.inverse_spec b.p.g ω (d.basis ω.1) (d.energy ω.1)
    (d.mem ω.1) (d.eig ω.1) (fun j => abs_pos.mp ((Real.exp_pos _).trans_le (h.2 j)))

theorem measurable_R : Measurable b.R :=
  (b.p.sample φ W).resolver.inverse_measurable b.p.g

theorem version (ω : Ω × ℝ) : b.spec.model.X ω = kernel16 (b.R ω) := rfl

end Critical.Record.Band
