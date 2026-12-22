import Critical.TransitFlatNear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatScalarInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace y)


variable {v : Input} {k : Grid 4} {X : ℝ}

theorem scale_row {T : ℝ} (b : g.Large X A) (ha : N ≤ A)
    (hy : y = -N/100) (hs : radiusTime y ≤ β)
    {f : ℝ → Input} (hw : ∀ᶠ u in 𝓝 (f t), g.Room u) (hf : HasDerivAt f v t)
    (h : g.Room (f t))
    (hr : (ν₀).real (h.safe (g.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hc : Trajectory.RightSlope (fun u => p.scalarAt (f u)) t T) :
    |radiusTime y * p.physicalRow h hw 0 v| ≤
      T + (1024/β^2)*‖kinetic v.2.1‖ + (4*Real.exp (-(9*A)))*‖v‖ := by
  subst y
  exact p.scalar_row h (b.later hs) ha hw v hr (.from_curve p hw hf hc)

theorem final_row {T σ : ℝ} (b : g.Large X A) (hb : β ≤ 1/100)
    (hy : y = -β*A) (hs : radiusTime y ≤ β) (hσ : 0 < σ)
    {f : ℝ → Input} {e : State} (hw : ∀ᶠ u in 𝓝 (f t), g.Room u)
    (hf : HasDerivAt f (0,e,0) t) (h : g.Room (f t))
    (hr : (ν₀).real (h.safe (g.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hc : Trajectory.RightSlope (fun u => p.scalarAt (f u)) t T) :
    |p.massRow h hw σ (fixedColumn σ (f t).2.1.2.1 e)| ≤
      T + (1024/β^2)*‖kinetic e‖ + (4*Real.exp (-(9*A)))*‖((0,e,0):Input)‖ := by
  have hp : 0 < (f t).2.1.2.1 :=
    pos_of_mul_pos_left (Real.pi_pos.trans_le h.inside.strength.1) (Real.sqrt_nonneg _)
  have he : 100*β*A ≤ A := mul_le_of_le_one_left g.pos.le (by linarith only [hb])
  rw [p.mass_physical,fixedColumn_eq hσ hp,map_neg,mul_neg,abs_neg]
  exact p.scale_row b he (by rw [hy]; ring) hs hw hf h hr hc

end Shot
end Gauge
end Critical.Shield.Method.Vary
