import Critical.ClockDiagonalComplete
import Critical.FastRows
import PaperAlignment.CommonMatrix

/-! A common measurement matrix. The physical tape and both variations of
the parameters are independent of this extra argument. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance readFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

def Allows (β : ℝ) (w : Input) (b : State) : Prop :=
  ‖kinetic b‖ ≤ 1/8 ∧ ∀ i j, |G w.2.1 i j - G b i j| ≤ β/256

theorem screen_as_corr (hc : ‖kinetic b‖ ≤ 1/8) :
    screen t₀ (kinetic b) = Screen.corr (matrixHeat (G b) (cube b hc)) t₀ := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [screen,harmonics_repr (shift_sum (Mass.pos y) hc),
    Screen.corr_repr _ (Mass.pos y)]
  rfl

theorem Allows.transfer {Z : Type} [MeasurableSpace Z] {d : Modes.Sample Z}
    (hb : Allows β w b) (hβ : 0 < β)
    (hs : Secure d t₀ (kinetic w.2.1) (t₀/β)) :
    Secure d t₀ (kinetic b) (2*(t₀/β)) := by
  apply Frozen.gap_change hs hb.1
  have ht := Mass.pos y
  have hx : ‖kinetic w.2.1‖ ≤ 1/8 := hs.2
  rw [screen_as_corr hx,screen_as_corr hb.1]
  refine (Reset.matrix_measurement _ _ ht (show 0 ≤ β/256 by positivity) hb.2).trans_eq ?_
  field_simp
  ring

theorem secure_read (hb : Allows β w b) :
    Secure (c₀).b t₀ (kinetic b) (2*(t₀/β)) :=
  hb.transfer q.beta (p.mode_frame h).1

open scoped Classical in
def atMatrix (b : State) (k : Grid 4) (w : Input) (z : ℕ → Ω) :=
  if h : g.Room w then ordinary (h.contact p.bound p.arc).b t₀ (kinetic b) k z else 0

theorem atMatrix_eq (b : State) (k : Grid 4) :
    p.atMatrix b k w = ordinary (c₀).b t₀ (kinetic b) k := by
  classical
  funext z
  rw [atMatrix,dif_pos h]

include h in
theorem atMatrix_self (k : Grid 4) :
    p.atMatrix w.2.1 k w = p.observedMode k w := by
  rw [p.atMatrix_eq h]
  exact funext fun z => (p.mode_read h k z).symm

include h in
theorem atMatrix_meas (hb : Allows β w b) (k : Grid 4) :
    Measurable (p.atMatrix b k w) := by
  rw [p.atMatrix_eq h]
  exact ordinary_meas (p.secure_read h hb) k

end Shot
end Gauge
end Critical.Shield.Method.Vary
