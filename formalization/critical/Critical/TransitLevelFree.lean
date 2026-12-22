import Critical.TransitLevelSites
import Critical.MeterMeasured
import Critical.TransitFreezeSigned
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelFreeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

structure FreeLevel (s : Gauge W φ m B N) (x : State) : Prop where
  around : ∀ᶠ z in 𝓝 (-N,x,(0:State)), s.Room z
  excludes : ∀ {y : ℝ} (_ : s.Shot y) (_ : y ≤ -β*N) (h : s.Room (-N,x,0)),
    h.Exclusion (s.grid.firstFace y) (crudePrice m)
  rare : ∀ {y : ℝ} (_ : s.Shot y) (_ : y ≤ -β*N) (h : s.Room (-N,x,0)),
    (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*N)

theorem free_levels (hc : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m B J H N)
    (R : ℝ) :
    ∀ᶠ J in atTop, ∀ᶠ N in atTop, ∀ (s : Gauge W φ m B N) {x : State} {u : ℝ},
      Trajectory.Body.Safe β J N x → Interior (s.sample x) P R u → s.FreeLevel x := by
  obtain ⟨H,hH,hr⟩ := (hcore.and (eventually_ge_atTop R)).exists
  obtain ⟨T,ht⟩ := hc
  filter_upwards [hH] with J hJ
  filter_upwards [hJ,interior_rooms W φ m B J R,eventually_ge_atTop T,
    eventually_ge_atTop |q.setup.loss.K|] with N hN hn hT hk
  intro s x u hx hi
  refine ⟨hn s hx hi,fun p hy => interior_exclusion hN hr s hx hi p hy,?_⟩
  intro y p hy h
  refine h.safe_price p.bound hk ?_ (interior_exclusion hN hr s hx hi p hy h)
  have he : N ≤ h.data.i.length := (neg_neg N).ge.trans_eq (record_length h.pos x).symm
  have hh := ht h.data.i (hT.trans he) h.data.size.strength
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  rw [show crudePrice m+2+1 = crudePrice m+3 by ring]
  exact mul_le_mul_of_nonpos_left he (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])

end Gauge
end Critical.Shield.Method.Vary
