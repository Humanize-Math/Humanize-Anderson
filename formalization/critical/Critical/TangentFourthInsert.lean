import Critical.TangentFourthProfile
import Critical.TangentFourthTriple
import Critical.TangentFourthSignal
import Critical.TangentStartMatterReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthInsertInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthInsertTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


open Shield.Alarm.OffBall.Collar

def inserted (p : s.Shot y) (h : s.Room w) (v : Input) (z : ℕ → Ω) : Grid 4 → ℝ :=
  (h.safe (s.grid.firstFace y)).indicator
    (fun z k => (p.insertionAt h v k z).re) z

theorem bare_travels (h : s.Room w) (hj : j < s.grid.k)
    (hy : y ∈ s.grid.arc j) (z : ℕ → Ω) (ht : (h.contact hj.le hy).S = σ^2) (hs : 0 < σ) :
    Travels ((h.contact hj.le hy).bare z) σ := by
  intro x r f hf
  have hh : (h.play j j).V (h.deck j (restore W z)) = (h.contact hj.le hy).b.V z :=
    (h.restored_read j z).trans (h.potential j z)
  have he : Real.sqrt (s.grid.t j) ≤ σ :=
    Real.sqrt_le_iff.mpr ⟨hs.le,(s.grid.onArc hj.le hy).before.trans_eq ht⟩
  have hl := Alarm.propagate h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j hs.le hj he (h.deck j (restore W z)) hf
  rw [Contact.bare,← hh,ContinuousLinearMap.neg_apply]
  simpa only [neg_one_smul] using hl.smul (-1)

theorem insertion_rate {t σ x Y : ℝ} (ht : 2 ≤ t) (hx : 1 ≤ x) (hs : 0 < σ) (hy : 0 ≤ Y)
    (hn : (4*149^4)*(t^135) ≤ x) :
    149^4 * (4*x^2*Y/σ^2*(x⁻¹)^3*t^4*t^4) ≤ t^(-127:ℤ)/σ^2*Y := by
  have hp := zero_lt_two.trans_le ht
  have h₀ := zero_lt_one.trans_le hx
  rw [show (-127:ℤ) = -((127:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast]
  rw [show 149^4 * (4*x^2*Y/σ^2*(x⁻¹)^3*t^4*t^4) =
    ((4*149^4)*(t^135)/x)*((t^127)⁻¹/σ^2*Y) by field_simp;ring]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one h₀).mpr hn)

structure FlatShot (p : s.Shot y) (h : s.Room w) (σ t : ℝ) : Prop where
  flat : ∀ z, Outer.Block.Flat σ 4 (t^4) (1+liftOp (h.contact p.bound p.arc) z)
  room : 0 < σ
  unit : σ ≤ 1
  large : 2 ≤ t
  length : 2 ≤ A
  ratio : (4*149^4)*(t^135) ≤ allowance β A

theorem Flight.insert (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.initialJet v s.surface z‖) (X₀*Y)) :
    Outer.Block.Fourth (ν₁) Set.univ σ (t^(-127:ℤ)/σ^2*Y) (p.inserted h v) := by
  have hz := r.zones
  have hh := hz.dynamic_weight hw hy hv hk
  rw [r.time] at hh
  have hp := f.room
  have hσ : Real.sqrt (s.grid.t (k₀)) ≤ σ := Real.sqrt_le_iff.mpr
    ⟨hp.le,(s.grid.onArc p.bound p.arc).before.trans_eq r.time⟩
  have hl : σ ≤ A^2*σ/4 := by
    have hu : 4 ≤ A^2 := by nlinarith only [f.length]
    linarith only [mul_le_mul_of_nonneg_right hu hp.le]
  have h₀ := zero_le_one.trans hz.big
  have ht := Outer.Block.Mark.of_charge (by positivity)
    (pow_le_one₀ (inv_nonneg.mpr h₀) (inv_le_one_of_one_le₀ hz.big)) hl (hz.dynamic v)
    (fun z => h.travel_velocity v z p.bound hσ) hh hp
  have hq := (ht.fourth hp f.unit f.flat f.flat).increase hp.le
    (insertion_rate f.large hz.big hp hy f.ratio)
  refine (hq.extend (h.safe_meas p.bound)).transfer (.of_forall fun z => ?_)
  funext k
  by_cases he : z ∈ E₀ <;>
    simp [inserted,he,Outer.Block.entry,insertionAt,wave_formula]

end Shot
end Gauge
end Critical.Shield.Method.Vary
