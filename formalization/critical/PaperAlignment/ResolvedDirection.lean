import PaperAlignment.PivotReadout
import Critical.PivotResolved
import Critical.MeterSpeed

/-! Actual shooting coordinates. Restore polynomial control of the
mass velocity from the matched scalar row before the final relaxation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance resolvedBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < g) (hq : g^2*N ≤ 64)

variable (he : |d| ≤ C)
  (hf : Matched (T.m 0) (T.b 0) C d N g a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)

theorem resolved_scalar (ρ : State) (hh : (resolved h p hg hq he hf hi ht).hit ρ) :
    |((resolved h p hg hq he hf hi ht).forward ρ).1| *
        Tangent.Radii.radius N A θ 0 ^ 2 ≤ 2*N := by
  let z := resolved h p hg hq he hf hi ht
  have hp := z.coordinates ρ hh
  have h₀ : |ρ.1| ≤ 1 := by linarith only [hp,abs_nonneg ρ.2.1,norm_nonneg ρ.2.2]
  let s := Tangent.Radii.radius N A θ 0
  have hs : 0 < s^2 := sq_pos_of_pos (p.pos (Nat.zero_le _))
  change |a / s^2 + ρ.1 / s^2| * s^2 ≤ 2*N
  rw [← add_div,abs_div,abs_of_pos hs,div_mul_cancel₀ _ hs.ne']
  exact (abs_add_le a ρ.1).trans (by linarith only [hf.small,h₀,h.ready.large])

theorem resolved_direction (S : Trajectory.Sensors State)
    (hw : w.2.1.2.1 = g)
    (hl : ∀ i, w ∈ S.use i → Trajectory.NearLip (S.read i) w)
    (hr : ∀ ρ, (resolved h p hg hq he hf hi ht).hit ρ →
      (resolved h p hg hq he hf hi ht).move ρ ∈ S.good w) :
    let z := resolved h p hg hq he hf hi ht
    ∃ ρ : State, T.matrix (Tangent.Radii.count N A θ) (Tangent.Match.trial a b g (1,ρ)) = 0 ∧
      |(z.forward ρ).1| * Tangent.Radii.radius N A θ 0 ^ 2 ≤ 2*N ∧
      |(z.forward ρ).2.1 + d*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) ∧
      ‖(z.forward ρ).2.2‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) ∧
      (∀ j ≤ Tangent.Radii.count N A θ, T.D j (Tangent.Match.trial a b g (1,ρ)) ≤
        4*(1+C)*(g*N^(-1/50:ℝ))*(Tangent.Radii.radius N A θ 0/
          Tangent.Radii.radius N A θ j)^(1/4:ℝ)) ∧
      ∀ i, w ∈ S.use i →
        Filter.limsup (fun u : ℝ => dist (S.read i (Trajectory.physicalRay w (z.forward ρ) u))
          (S.read i w) / |u|) (𝓝[≠] 0) ≤ S.rate i := by
  intro z
  obtain ⟨ρ,hh,_,_,_,hv,hG,_,hd,hr'⟩ := z.T_testdir S hw hl hr
  exact ⟨ρ,(resolved_finish h p hg hq he hf hi ht ρ).mp hh,
    resolved_scalar h p hg hq he hf hi ht ρ hh,hv,hG,hd,hr'⟩

end Shooting
end Critical.Shield.Method.Vary
