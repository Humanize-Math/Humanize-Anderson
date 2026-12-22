import PaperAlignment.TracePhysical
import Critical.SeedWork
import Critical.BandRun

/-! Spectral realization of Proposition trtransfer at an arbitrary
recorded point, with the physical eigenbasis and the original noise. -/
noncomputable section
namespace Critical.Record.Point
open PAM4D FixedMass MeasureTheory Readout Modes Seed
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {L N β : ℝ} (p : Point N L)

def projected (ω : Ω × ℝ) :=
  TraceOverlap.trace N ((p.sample φ W).basis ω.1)
    (fun j => (p.sample φ W).energy ω.1 j - p.g*ω.2)

theorem projected_integrable :
    Integrable (p.projected φ W) (normalProduct P : Measure (Ω × ℝ)) := by
  let d := p.sample φ W
  exact dampedTrace_integrable (D := LowProject.rank N)
    (W := fun j ω => LowProject.weight N (d.basis ω) j)
    (t := fun j ω => d.energy ω j)
    (fun i z => (LowProject.weight_range N (d.basis z) i).1)
    (fun z => LowProject.weight_sum N (d.basis z))
    (fun i => LowProject.weight_measurable N i (d.modes i)) d.mt P p.g

variable {φ W p} {C F n K : ℝ}
theorem trace_estimates {a : p.Layers φ W C β} (d : Insertions.LocalCosts a F)
    (hn : N ≤ n)
    (hc : ∀ i < a.k, (a.cells i : ℝ)*(a.layer i).t^2 ≤ 1)
    (he : ∀ i < a.k, d.err i ≤ (a.layer i).t^2 * Real.exp (-(K+3)*n)) :
    let μ := (normalProduct P : Measure (Ω × ℝ))
    (1 + ∫ ω, p.projected φ W ω ∂μ) ≤ (C+1)*Real.exp (4*β*N) ∧
    (∀ i < a.k, ∀ t ∈ Set.Icc (0:ℝ) 1, Cells.mean
      (traceMean μ (((a.layer i).layer μ).level.Y N)) t ≤ C*Real.exp (4*β*N)) ∧
    ∀ σ ∈ Set.Icc (Real.exp (-n)) 1, ∀ m ≤ a.k,
      (∫ ω, nuc (a.start σ 0 ω - a.start σ m ω) ∂μ) ≤
        C * F * σ⁻¹^2 * Real.exp (4*β*N) * (∑ i ∈ Finset.range m, d.weight i) +
        Real.exp (-K*n) := by
  let y := p.sample φ W
  exact d.trtransfer (fun ω => y.basis ω.1) (fun ω j => y.energy ω.1 j - p.g*ω.2)
    (fun ω => y.mem ω.1) (fun ω j => shifted_eig p.g ω _ (y.eig ω.1 j))
    (p.projected_integrable φ W) hn hc he

end Critical.Record.Point
