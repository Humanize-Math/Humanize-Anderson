import Critical.RadialCompareRead
import Critical.RollingMargin

/-! The fixed-reference expectation at a face is a function of its
heat symbol, incoming sample and observation radius. It does not
depend on the remainder of the chosen mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

def Realizes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : RealAxis.HeatSymbol) (b : Sample (Space Ω)) (y : ℝ)
    (w : Contact (ℕ → Ω) β) : Prop :=
  w.s = -y ∧ w.b = restrictSample (restore_measurable W) b ∧ w.a = d

open Classical in
def phaseMean (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (β : ℝ) (d : RealAxis.HeatSymbol) (b : Sample (Space Ω)) (y : ℝ) : ℝ :=
  if h : ∃ w : Contact (ℕ → Ω) β, Realizes W d b y w then
    h.choose.physicalMean (Seed.product P : Measure (ℕ → Ω))
  else 0

theorem Realizes.unique {d : RealAxis.HeatSymbol} {b : Sample (Space Ω)}
    {w v : Contact (ℕ → Ω) β} (h : Realizes W d b y w) (g : Realizes W d b y v) :
    w = v := by
  have hs := h.1.trans g.1.symm
  have hb := h.2.1.trans g.2.1.symm
  have ha := h.2.2.trans g.2.2.symm
  cases w
  cases v
  cases hs
  cases hb
  cases ha
  rfl

theorem Realizes.mean {d : RealAxis.HeatSymbol} {b : Sample (Space Ω)}
    {w : Contact (ℕ → Ω) β} (h : Realizes W d b y w) :
    w.physicalMean (Seed.product P : Measure (ℕ → Ω)) = phaseMean W β d b y := by
  have he : ∃ v : Contact (ℕ → Ω) β, Realizes W d b y v := ⟨w,h⟩
  rw [phaseMean,dif_pos he,h.unique he.choose_spec]

def phaseAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Course (Space Ω) m) (j : ℕ) (y : ℝ) := phaseMean W β a.a (a.pre j) y

theorem Gauge.read_phase (s : Gauge W φ m B N) {x : State} {j : ℕ}
    (hi : Face (s.sample x) y j) (hp : Principal (record s.pos x).kinetic) :
    s.read x j y = phaseAt W (s.sample x) j y := by
  rw [s.read_eq hi hp]
  exact Realizes.mean (W := W) (d := (s.sample x).a) (b := (s.sample x).pre j)
    (y := y) (β := β) (w := m.physicalContact W φ q (record s.pos x) (s.mesh x)
      (s.start x) ((s.mesh x).onArc hi.bound hi.inside) (s.fits_at x) hp s.step) ⟨rfl,rfl,rfl⟩

end Critical.Shield.Method.Vary
