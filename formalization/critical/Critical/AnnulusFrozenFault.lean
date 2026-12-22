import Critical.AnnulusFrozenCompare
import Critical.AnnulusFrozenPlay
import Critical.AnnulusFrozenDerivative

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenFaultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge.Room
variable (h : s.Room w)
open RealAxis.HeatSymbol

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

open Tangent
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def frozenFailure (j : ℕ) (z : Space Ω) (y : UnitTorus) :=
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  Screen.rayleigh (decisionMatrix) (Screen.form ((h.frozenStage j).A z)) t (testing (m.width.B*r) y) <
    6*(10*q.setup.δ) ∧ (m.probes r).run (h.frozenStage j) (decisionMatrix) t
      (m.C*(⌊A⌋₊:ℝ)*r) z y < 2*m.H


def enlargedFailure (j : ℕ) (i : Fin (s.grid.tiles j).n) :=
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  {z : Space Ω | ∃ y : UnitTorus, dist y ((s.grid.tiles j).center i) ≤ r ∧
    Screen.rayleigh h.symbol (Screen.form ((h.frozenStage j).A z)) t (testing (m.width.B*r) y) <
      6*(δ₀) ∧ (m.probes r).run (h.frozenStage j) h.symbol t
        (m.C*(⌊A⌋₊:ℝ)*r) z y < 2*112}
def frozenFaultTape (j : ℕ) :=
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  Strike.zone (h.frozenPlay j j) (decisionMatrix) (m.probes r) t (10*q.setup.δ)
    (m.width.B*r) (m.C*(⌊A⌋₊:ℝ)*r) m.H

theorem frozenFault_meas (hj : j < s.grid.k) : MeasurableSet (h.frozenFaultTape j) :=
  Strike.zone_meas _ _ _ _ _ _ (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (h.frozenPlay_gap hj) (h.frozenPlay_measurable j j)

theorem frozenFailed_iff (j : ℕ) (z : Space Ω) :
    h.deck j z ∈ h.frozenFaultTape j ↔ ∃ y, h.frozenFailure j z y := by
  simp only [frozenFaultTape,Strike.zone,mem_setOf_eq,Probes.run,h.frozenPlay_eq,frozenFailure]

theorem frozenClean_of_pass (j : ℕ) {z : ℕ → Ω}
    (hz : h.deck j (restore W z) ∉ h.frozenFaultTape j) : h.FrozenClean j z := by
  intro y
  by_contra! h'
  exact hz ((h.frozenFailed_iff _ _).mpr ⟨y,h'⟩)


theorem frozenFault_price (hj : j < s.grid.k) (hH : m.H ≤ 104) :
    (ν₀).real ((h.deck j ∘ restore W) ⁻¹' h.frozenFaultTape j) ≤
      ∑ i, (supply P).real (h.enlargedFailure j i) := by
  rw [h.deck_probability _ (h.frozenFault_meas hj)]
  refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (h.enlargedFailure j))
  intro z hz
  obtain ⟨y,hy⟩ := (h.frozenFailed_iff j z).mp hz
  refine mem_iUnion.mpr ⟨(s.grid.tiles j).label y,y,(s.grid.tiles j).near y,?_⟩
  have hh := h.frozen_lower hj.le z _ (s.grid.step j hj).1 (s.grid.drift j hj).2
  refine Frozen.compare_zone h.symbol (hd₀) q.setup.small (s.grid.pos _) (h.frozenStage j) hh _ hH ?_
  rw [h.frozen_pick]
  exact hy

end Gauge.Room
end Critical.Shield.Method.Vary

