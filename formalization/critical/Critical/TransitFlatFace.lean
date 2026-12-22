import Critical.TransitFlatNear
import Critical.TransitLevelVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatFaceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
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



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)




variable (g : Gauge W φ m B A)

/-- Height at the first face which reaches the terminal radius. -/
def firstHeight (x : State) :=
  let a := g.sample x
  let y := a.r.logPoint a.r.k
  heightAt a P (a.r.firstFace y) y

def lastHeight (x : State) :=
  let a := g.sample x
  heightAt a P a.r.k (a.r.logPoint a.r.k)

def lastJump (x : State) := g.lastHeight x - g.firstHeight x

theorem last_eq (hx : Trajectory.Body.Inside A x) :
    g.lastHeight x = x.2.1^2 * terminalValue (g.sample x) P := by
  have he : (g.sample x).i.variance = x.2.1^2 := by
    change (record g.pos x).g ^ 2 = x.2.1^2
    rw [(values g.pos _ hx).2.1]
  rw [← he,terminalValue,mul_div_cancel₀ _ (g.sample x).i.variance_pos.ne']
  rfl

theorem scan_terminal (x : State) :
    g.scanField A x (-β*A) =
      courseField (g.sample x) ((g.sample x).r.firstFace (-β*A)) (-β*A) := by
  let a := g.rolling A x
  let b := g.sample x
  have h : Sync a b := g.rolling_sync g x le_rfl rfl
  have hb : -β*A ≤ b.r.logPoint b.r.k := (final_radius b).ge
  have ha : -β*A ≤ a.r.logPoint a.r.k := (final_radius a).ge
  have hx : b.r.logPoint 0 ≤ -β*A :=
    (b.r.logPoint_mono (Nat.zero_le _)).trans_eq (final_radius b)
  obtain ⟨eq,hp⟩ := b.r.first_match a.r h.start.symm hx hb ha
  change courseField a (a.r.firstFace (-β*A)) (-β*A) =
    courseField b (b.r.firstFace (-β*A)) (-β*A)
  rw [← eq,courseField,courseField,h.symbol,h.phase _ (fun l hl => (hp l hl).symm)]

theorem scalar_first (p : g.Shot (-β*A)) (h : g.Room (-A,x,0)) :
    p.scalarAt (-A,x,0) = g.firstHeight x := by
  rw [Shot.scalarAt,← p.mean_eq 0 h (by simp)]
  change radiusTime (-β*A) * g.scanMean (- -A) x (-β*A) 0 = _
  rw [neg_neg,scanMean,g.scan_terminal]
  dsimp only [firstHeight]
  rw [final_radius]
  rfl

end Gauge
end Critical.Shield.Method.Vary
