import Critical.TransitArcDropLimit
import Critical.TransitArcDropSites

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDropSpatialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 210000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)



variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

namespace Room
variable {s} (h : s.Room (-N,x,0)) {n : ℕ}

include h in
theorem desk_remote (hn : n < s.grid.k) (hh : CrossRange m φ B κ d)
    (hw : CrossWindow q B N C κ)
    (hx : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024)
    {b f : ℝ → Modes.Sample (ℕ → Ω)}
    (hb : b r = s.gridPhase n x) (hf : f r = s.gridPhase (n+1) x) :
    Meter.Drop.Remote (s.dropBudget d n hn) (s.grid.tiles n) law₀
      (Meter.Drop.tile (s.grid.tiles n) b f r (s.grid.t (n+1)) a) := by
  obtain ⟨hp,hr⟩ := h.desk_geometry hh hw hn
  obtain ⟨F,hF,hm,hb',hl⟩ := h.desk_entries hn hw.floor hx ha hh.decay
    (hw.pi _ (s.grid.last _ hn)) hb hf
  let X := Meter.Drop.tile (s.grid.tiles n) b f r (s.grid.t (n+1)) a
  suffices hs : Nonempty (GridDrop.Sites (s.dropBudget d n hn) W φ m h.data.i s.grid n
      (s.grid.tiles n) X) from hs.some.remote (Real.exp_pos _) (Real.exp_pos _)
  refine ⟨⟨hn,hp,F,hF,hm,fun i u => (hb' i u).trans hw.bound,?_,?_⟩⟩
  · intro i
    refine le_trans ?_ hw.fourth
    refine (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
      (integrable_const ((jumpBound q κ)^4)) (Eventually.of_forall fun z => ?_)).trans_eq (by simp)
    change X i z ^ 4 ≤ _
    unfold X
    rw [hF]
    have he := pow_le_pow_left₀ (abs_nonneg _) (hb' i (m.restoredTape W φ h.data.i s.grid n z)) 4
    rwa [show 4 = 2*2 from rfl,pow_mul,sq_abs,← pow_mul] at he
  intro i R hR u v hv
  change Z*N*Real.sqrt (s.grid.t (n+1))/8 ≤ R at hR
  have he : m.cellRadius s.grid ⌊N⌋₊ n ≤ R/2 := by linarith only [hr,hR]
  refine (hl i R he u v hv).trans ?_
  have hpos : 0 ≤ R := by
    have := d.sep
    have := s.pos
    exact le_trans (by positivity) hR
  exact mul_le_mul (s.desk_error hh hw) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hh.share) (by positivity)))
    (Real.exp_pos _).le (Real.exp_pos _).le

end Room
end Gauge
end Critical.Shield.Method.Vary
