import Critical.TransitArcDropGrowth
import Critical.TransitArcDropRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDropOrdinaryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room
variable {s} (h : s.Room (-N,x,0)) {n l : ℕ}


variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}
open Meter.Drop

include h in
theorem desk_variance (hn : n < s.grid.k) (hh : CrossRange m φ B κ d)
    (hc : CrossWindow q B N C κ) (hr : RawWindow q N C Z θ₁ κ)
    (hx : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024) :
    variance (Meter.ordinary (s.gridPhase n x) (s.grid.t (n+1)) a 0) law₀ ≤
      (GridDrop.envelope β N)^2 := by
  let w := Real.sqrt (s.grid.t (n+1))
  let g := s.grid.tiles n
  have ha' : ‖a‖ ≤ 1/8 := ha.trans (by linarith only [q.short])
  have hw : 0 < w := Real.sqrt_pos.mpr (s.grid.pos _)
  have he : w^2 = s.grid.t (n+1) := Real.sq_sqrt (s.grid.pos _).le
  have hu : w ≤ 1 := Real.sqrt_le_one.mpr (s.grid.unit _ hn)
  have hd := half_pos q.beta
  obtain ⟨hp,hp'⟩ := h.desk_geometry hh hc hn
  obtain ⟨e,he₁,he₂,he₃⟩ := h.desk_media hn (Or.inl rfl) hx ha ha' hh.decay
    (hc.pi _ (s.grid.last _ hn))
  let F (i : Fin g.n) (z : Critical.Shield.Method.Tape n) := Meter.Drop.output g i a ((e z).state unitVector)
  have hm (i) : Measurable (F i) :=
    (output_meas g i a).comp (state_measurable _ e (h.desk_ref n n) he₁)
  have hb (i z) : |F i z| ≤ outputSize (β/2) κ :=
    output_fixed hw hu hd hh.decay.1 g i (he₃ z)
  have hD : 0 ≤ outputSize (β/2) κ := by
    have := greenCost_nonneg hd κ 1
    unfold outputSize
    positivity
  have hZ := mul_pos d.sep s.pos
  refine le_trans (GridDrop.local_variance m W φ h.data.i hn hw hu hD
    (Real.exp_pos (C*N)).le d.decay hZ hp F hm hb ?_ (a:=Meter.refSum (w^2) a 0) ?_) hr.cost
  · intro i R hR u v hv
    have h₀ : m.cellRadius s.grid ⌊N⌋₊ n ≤ R/2 := by
      unfold w at hR
      linarith only [hp',hR]
    obtain ⟨hpos,hag⟩ := h.desk_agree hn hc.floor h₀ u v hv
    refine le_trans (output_difference hw hu hd hh.decay.1 g i (he₃ u)
      (he₂ u) (he₂ v) (R:=R) ?_) ?_
    · rw [he₁,he₁]
      exact hag _ (Or.inl rfl)
    have hR' : 0 ≤ R := le_trans (by positivity) hR
    exact mul_le_mul (s.ordinary_error hh hc hr) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hh.share) (div_nonneg hR' hw.le)))
      (Real.exp_pos _).le (Real.exp_pos _).le
  intro z
  have hv := (he₁ _).trans (h.desk_pre n z)
  have hi := output_sum hw g (h.principal_gridPhase n) hv
  exact (congrArg (fun t => Meter.ordinary (s.gridPhase n x) t a 0 z+Meter.refSum (w^2) a 0)
    he.symm).trans hi

end Room
end Gauge
end Critical.Shield.Method.Vary
