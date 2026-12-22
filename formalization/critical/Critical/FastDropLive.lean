import Critical.FastDropGrid
import Critical.FastDropRegion
import Critical.AlarmMassSupport
import Critical.MeterReplay

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastDropLiveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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

def basePoint (x : State) := record (show 0 < - -N by rw [neg_neg]; exact s.pos) x

def labels (x : State) (n : ℕ) (l : Fin (s.grid.tiles n).n) : Set (ℕ → Ω) :=
  let b := s.basePoint x
  restore W ⁻¹' m.active W φ b.i s.grid B b.c b.kinetic (Readout.reference b)
    s.rolling_good.2.1.1 n l

theorem labels_measurable (x : State) (n : ℕ) (l : Fin (s.grid.tiles n).n) :
    MeasurableSet (s.labels x n l) :=
  (restore_measurable W) (CellsData.event_measurable _ _)

private theorem active_mass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (ι : Cutoff)
    {τ n : ℝ} (g : Mesh q.setup N τ) (B c : ℝ) (d : Modes.Kinetic)
    (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ) (l : Fin (g.tiles j).n) :
    (law₀).real (restore W ⁻¹' m.active W φ ι g B c d a hn j l) =
      (supply P).real (m.active W φ ι g B c d a hn j l) := by
  rw [m.active_eq]
  have ha := m.event_measurable ι g B c d a hn j l
  have he := congrArg (fun μ : Measure (Tape j) => μ (m.event ι g B c d a hn j l))
    (m.restore_law W φ ι g j)
  dsimp only at he
  rw [Measure.map_apply ((m.data_measurable W φ ι g j).comp (restore_measurable W)) ha,
      Measure.map_apply (m.data_measurable W φ ι g j) ha] at he
  exact congrArg ENNReal.toReal he

theorem labels_prob (x : State) (n : ℕ) (l : Fin (s.grid.tiles n).n) :
    let b := s.basePoint x
    (law₀).real (s.labels x n l) = (supply P).real
      (m.active W φ b.i s.grid B b.c b.kinetic (Readout.reference b) s.rolling_good.2.1.1 n l) :=
  active_mass W φ m _ s.grid _ _ _ _ s.rolling_good.2.1.1 n l

private theorem update_eq {Z : Type} [MeasurableSpace Z] {n : ℕ}
    (l : CutLayer Z n) (ω : Z) :
    (l.sample (fun _ => true)).V ω - (l.sample (fun _ => false)).V ω = l.U (fun _ => true) ω := by
  simp only [CutLayer.sample,CutLayer.U,Screen.correction,l.empty,mul_zero,zero_mul,smul_zero,
    add_zero,add_sub_cancel_left]

variable {s} in
theorem Room.layer_delta (h : s.Room (-N,x,0)) (n : ℕ) (z : ℕ → Ω) :
    (s.gridPhase (n+1) x).V z - (s.gridPhase n x).V z =
      (m.staged h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 n n).U (fun _ => true) (h.deck n (restore W z)) := by
  let l := m.live W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 n
  let u := restore W z
  have hh := m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 n u n le_rfl
  rw [← update_eq]
  unfold Room.deck
  rw [hh,hh,update_eq,h.gridPhase_eq,h.gridPhase_eq]
  change l.start.V u + l.U (fun _ => true) u - l.start.V u = _
  rw [add_sub_cancel_left]

variable {s} in
theorem Room.site_clear (h : s.Room (-N,x,0)) (n : ℕ) (z : ℕ → Ω)
    (i : Fin (s.grid.tiles n).n)
    (hh : ∀ l ∈ Alarm.Mass.neighborhood (s.grid.tiles n) i 4, z ∉ s.labels x n l)
    (f : UnitTorusL2)
    (hf : Alarm.Inside f ((s.grid.tiles n).center i) (Real.sqrt (s.grid.t (n+1)))) :
    ((s.gridPhase (n+1) x).V z - (s.gridPhase n x).V z) f = 0 := by
  rw [h.layer_delta]
  refine (insertion_cell h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 n i _ f hf).2 ?_
  intro l hl
  have h₀ : restore W z ∉ m.active W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 n l := hh l hl
  rw [m.active_eq] at h₀
  exact h₀

end Gauge
end Critical.Shield.Method.Vary

