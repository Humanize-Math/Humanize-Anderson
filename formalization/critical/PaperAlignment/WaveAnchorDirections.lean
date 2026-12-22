import PaperAlignment.WaveAverageTmatrix
import PaperAlignment.CommonModeMatrix

/-! Use the ten modes with the exact native even projection. The
principal matrix contributes a linear symbol difference before
reconstruction and cannot be dropped from the comparison. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorDirectionsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorDirectionsVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

open Waves

theorem anchor_coord (G : KineticMatrix) (k : Grid 4) :
    coord G k = matrixSymbol G k - matrixSymbol 1 k := by
  simp only [coord,matrixSymbol,add_sub_add_left_eq_sub,matrixForm,Matrix.sub_apply,
    periodicFrequency,gridPoint,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem anchor_axis (i : Fin 4) : TwoLoop.Return.Difference.axis i = axis i := by
  ext j
  simp [axis,TwoLoop.Return.Difference.axis,Pi.single_apply,eq_comm]

def projectedReading (G : KineticMatrix) (f : Grid 4 → ℝ) (k : Grid 4) :=
  coord G k + difference f k

theorem native_reconstruct (hs : ∀ i j, G₀ i j = G₀ j i) (f : Grid 4 → ℝ) :
    reconstruct (projectedReading G₀ f) = G₀ + TwoLoop.Physical.matrix f := by
  have hp := Real.pi_pos
  ext i l
  simp only [Waves.reconstruct,Matrix.of_apply,Matrix.add_apply,TwoLoop.Physical.matrix,
    Critical.Coordinates.extract,projectedReading,TwoLoop.Physical.diff,
    TwoLoop.Return.Difference.direction,TwoLoop.Return.Difference.unit,anchor_axis]
  by_cases h : i = l
  · subst l
    simp only [if_true,one_axis,difference]
    field_simp
    ring
  simp only [if_neg h,if_true,two_axes _ i l h,one_axis,hs l i,difference]
  field_simp
  ring

theorem anchor_polarize (hs : ∀ i j, G₀ i j = G₀ j i) (f : Grid 4 → ℝ)
    (h : ∀ k ∈ directions, |(∫ ω, p.diagGap k ω ∂supply P) -
      (matrixSymbol G₀ k - matrixSymbol 1 k + difference f k)| ≤ D) (i l : Fin 4) :
    |p.fixedTensor (Shield.law P) i l - (G₀ + TwoLoop.Physical.matrix f) i l| ≤ D := by
  have hh (k) (hk : k ∈ directions) :
      |(∫ ω, p.diagGap k ω ∂supply P) - projectedReading G₀ f k| ≤ D := by
    rw [projectedReading,anchor_coord]
    exact h k hk
  rw [←native_reconstruct hs f]
  exact reconstruct_error (f:=fun k => ∫ ω, p.diagGap k ω ∂supply P)
    (g:=projectedReading G₀ f) (fun i => hh _ (mem_one i))
    (fun i j h => hh _ (mem_pair i j h)) i l

end Critical.Shield.Reset.Comparison
end
