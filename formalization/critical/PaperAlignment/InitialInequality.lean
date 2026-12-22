import PaperAlignment.InitialTrial

/-! Simultaneous bounds on the complete trial vector. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance initialInequalityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}



namespace Shooting



open Tangent.Origin

theorem all_trials {Λ ε M : ℝ} (hc : 24 ≤ C) (he : 0 < ε)
    (hm : T.m 0 (1,a,b,0) = 0) (hv : T.b 0 (1,a,b,0) = 0)
    (hs : Partials (T.m 0) (T.b 0) 24 g (ε/2))
    (h₁ : ‖T.z 0 (0,1,0,0)‖ ≤ ε/2) (h₂ : ‖T.z 0 (0,0,g,0)‖ ≤ ε/2)
    (h₃ : ∀ u, ‖T.z 0 (0,0,0,u) - u‖ ≤ ε/2*‖u‖)
    (h₀ : ‖T.z 0 (1,a,b,0)‖ ≤ Λ*g*M/2)
    (hd : Columns (T.D 0) a b g (C*M) C)
    (hf : Columns (T.F 0) a b g (Λ*g*M/2) (ε/2))
    (hu : Columns (T.U 0) a b g (Λ*g^3*M) (Λ*g^3)) (hg : 0 < g) :
    initialData T a b C g M ε Λ ∧ trialRows T a b g (ε/2) := by
  refine ⟨?_,trial_rows hm hv hs h₁ h₂ h₃⟩
  have he' := half_le_self he.le
  have hC := mul_le_mul_of_nonneg_right hc (sq_nonneg g)
  have hh : Partials (T.m 0) (T.b 0) C g ε :=
    ⟨hs.scalar.trans he',hs.noise.trans he',
     fun u => (hs.matrix u).trans (mul_le_mul_of_nonneg_right he' (norm_nonneg u)),
     hs.massVar.trans hC,hs.noiseVar.trans (mul_le_mul_of_nonneg_right he' hg.le),
     fun u => (hs.matrixVar u).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg u))⟩
  refine initialData_of_columns hm hv hh hd ⟨mean_cost hf.toInitialCost,?_,?_,?_,?_⟩ hu
  · simpa only [meanCost,sub_zero,add_halves] using add_le_add h₀ hf.length
  · simpa only [meanCost,sub_zero,add_halves] using add_le_add h₁ hf.mass
  · simpa only [meanCost,sub_zero,add_halves] using add_le_add h₂ hf.noise
  · intro u
    exact (add_le_add (h₃ u) (hf.matrix u)).trans_eq (by ring)

end Shooting
end Critical.Shield.Method.Vary
