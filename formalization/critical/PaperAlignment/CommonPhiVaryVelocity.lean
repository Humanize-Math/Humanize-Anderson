import PaperAlignment.CommonPhiVaryMask
import PaperAlignment.CommonPhiVaryUpdate

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryVelocityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


namespace PhiPlane
variable (h : PhiPlane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)
  {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : Approaching H Gₐ)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)

include hm in
theorem moving_velocity_chord (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase 0 z) (fun n => (hb n).phase 0 z)
      (h.phase 0 z) D) (hj : j ≤ s.grid.k) (hs : ∀ i < j, h.Clean i z) :
    Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) (h.velocity v z D j) := by
  induction j with
  | zero => exact cp
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj) (fun l hl => hs l (Nat.lt_succ_of_lt hl))
    have hmask := moving_mask_chord h hj z hm ha hb ch hh (hs k (Nat.lt_succ_self _))
    rw [PhiPlane.velocity,h.evolve]
    simp_rw [fun n => (ha n).evolve k z,fun n => (hb n).evolve k z]
    exact moving_update hm hh hmask

end PhiPlane
end Critical.Shield.Prescribed
