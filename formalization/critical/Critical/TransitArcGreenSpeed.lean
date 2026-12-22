import Critical.TransitArcGreenQuiet
import Critical.DecaySupportFlow
import Critical.CollarAnnulus
import Critical.TangentStartTape
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenSpeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ}


variable (h : s.Room w)
open Critical.Collar
local notation "UV" => UnitTorusL2
local notation "Dom" => UnitTorusDomain

theorem stage_speed (hj : j ≤ s.grid.k) (hr : 0 < R)
    (ht : s.grid.t j ≤ R^2) (z : Space Ω) : speed R ((h.stage j).A z) := by
  intro χ hχ a b hab u v hu hv
  have he : Decay.Separate χ R a b u v := ⟨hr,hχ,hab,hu,hv⟩
  let hn := s.rolling_good.2.1.1
  let p := (m.rule W s.grid (Readout.reference h.data) ⌊A⌋₊).paint s.grid hn h.source
  have h₀ : ⟪h.source.V z (u:UV),(v:UV)⟫_ℂ = 0 :=
    he.initial φ (Seed.copy W 0) B h.data.i h.data.c h.data.kinetic z
  have hk : ⟪h.source.ref.D u,(v:UV)⟫_ℂ = 0 := he.kinetic h.cube
  have hi (i : ℕ) (hl : i ≤ j) :
      ⟪((p.flow s.grid hn).before h.source i).A z u,(v:UV)⟫_ℂ = 0 := by
    induction i with
    | zero =>
      rw [Flow.before,Sample.apply,inner_add_left,hk,h₀,add_zero]
    | succ i ih =>
      have ht' : s.grid.t (i+1) ≤ 2*R^2 := (s.grid.increasing hl hj).trans
        (ht.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 2)))
      have hh := he.layer_change p s.grid hn h.source z i ht' (fun _ => true)
      have hd : ((p.flow s.grid hn).before h.source (i+1)).A z u =
          ((p.flow s.grid hn).before h.source i).A z u +
            ((p.flow s.grid hn).layer h.source i).U (fun _ => true) z (u:UV) := by
        rw [Flow.before,Sample.apply,Sample.apply]
        exact (add_assoc _ _ _).symm
      rw [hd,inner_add_left,ih (Nat.le_of_succ_le hl),hh,add_zero]
  exact hi j le_rfl

theorem stage_prepared (hj : j ≤ s.grid.k) (hr : 0 < R)
    (ht : s.grid.t j ≤ R^2) (z : ℕ → Ω) :
    Decay.Prepared ((h.stage j).V (restore W z)) R heatCost := by
  rw [← h.potential,← h.restored_read]
  intro ψ k g hg
  exact tape_cost_closed h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j s.width s.rolling_good j hj hr ht (h.deck j (restore W z)) g hg

end Room
end Gauge
end Critical.Shield.Method.Vary
