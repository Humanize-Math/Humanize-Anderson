import PaperAlignment.WaveAverageTphysical
import PaperAlignment.WaveAverageSrecord

/-! Integrated kernel bounds uniform across all recorded sections.
The choice of admissible replacement reference is unrestricted. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} {q : Plan β} (m : Method q.setup)

open Stay.Source.EndpointKernel Cluster MatrixSmoothing
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem record_kernel (L B : ℝ) (hm : MovingProbes m) (hprof : m.Profiles)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1/4) :
    ∃ B₂ C₄ : ℝ, 0 ≤ B₂ ∧ 0 ≤ C₄ ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r),
    let y := recordContact W φ m p r h ht hp hd u
    ∀ v : Reference y,
    let z := recordWidth W φ m p r h ht hp hd u v hσ hu
    Waves.Kernel.Weighted (Shield.law P) (z.centered (Shield.law P)) (Real.sqrt y.S) B₂ ∧
    connectedPrice (Shield.law P) (z.centered (Shield.law P)) ≤ C₄*y.S^2 := by
  have hσ' : 0 < 4*σ := by positivity
  have hu' : 4*σ ≤ 1 := by linarith
  obtain ⟨A,C,c,hA,hC,hc,H⟩ := shifted_locality W φ q m (L:=L) (B:=B) hσ' hu' hprof
  have hc' : 0 < c/Slots.span (Fin 2) := div_pos hc (Slots.span_pos _)
  have hc'' : 0 < pairRate (c/Slots.span (Fin 2)) := by unfold pairRate; positivity
  obtain ⟨D,hD,hd⟩ := exists_integral_unitTorus_radial_exp_le hc''
  obtain ⟨E,hE,he⟩ := exists_integral_unitTorus_radial_exp_le (fourRate_pos hc)
  have hp₂ := Slots.prefactor_nonneg (Fin 2) A c
  have hp₄ := Slots.prefactor_nonneg (Fin 4) A c
  refine ⟨Slots.prefactor (Fin 2) A c*C^2 * amplification (c/Slots.span (Fin 2))*D^3,
    Slots.prefactor (Fin 4) A c * (2*C)^4 * E^7,
    by unfold amplification; positivity,by positivity,?_⟩
  filter_upwards [H] with N hn
  intro p r h ht hp hh u y v z
  let j := u.k-1
  let T := m.data W φ p.i r j
  let d := m.tapeContact W φ q p r h ht hp hh u j
  let a := match_anchor v d rfl
  have hy : paperHeatEntry v.changed hσ' hu' = revised a hσ' hu' ∘ T := by
    funext ω l
    refine match_revised hσ' hu' (v:=d) v rfl rfl ?_ l
    exact (data_potential W φ q m p r h ht hp hh u ω 0).symm
  obtain ⟨hpad,hk⟩ := hn p r h ht hp hh u
  have hs : SpatialSplit (supply P) T (A*Real.sqrt y.S) :=
    split_supply W φ m p.i r (prior_index W φ q p r h u) hpad
  have hw : 0 < Real.sqrt y.S := Real.sqrt_pos.mpr y.positive
  exact physical_budget hσ' hu' z rfl rfl hy (hk a) hc hC.le (zero_lt_one.trans_le hA)
    (m.data_measurable W φ p.i r j) hs (recorded_stationary W φ m p r h ht hp hh u v hm)
    hD hE (hd hw) (he hw)

end Critical.Shield.Reset.Comparison
end
