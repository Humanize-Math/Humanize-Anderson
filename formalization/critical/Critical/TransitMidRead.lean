import Critical.TransitFreezeRegular
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMidReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge.Room
variable {w : Input} (h : s.Room w)
open RealAxis.HeatSymbol

theorem mid_read (hj : s.grid.firstFace (-Critical.Budget.a*Z) ≤ s.grid.k)
    (hy : -Critical.Budget.a*Z ∈ s.grid.arc (s.grid.firstFace (-Critical.Budget.a*Z)))
    {f : Fourier → ℝ} (hf : Controlled L f) :
    s.still Z f w = ∫ z,
      f (realPart (kernel16 ((h.seen hj hy).atDamping (Lens.dampRate Z) z)))
      ∂(Seed.product P : Measure (ℕ → Ω)) := by
  let j := s.grid.firstFace (-Critical.Budget.a*Z)
  let d := h.full_view hj hy
  let F : Operator → ℝ := fun R => f (realPart (kernel16 R))
  have hm : Measurable F := hf.continuous.measurable.comp
    (realPart_lipschitz.continuous.measurable.comp kernel16_continuous.measurable)
  have he : d.s = Critical.Budget.a*Z := by
    change -(-Critical.Budget.a*Z) = _
    ring
  have hp : 0 < Lens.dampRate Z := Real.exp_pos _
  let hn := s.rolling_good.2.1.1
  let b := m.startAt h.data.i s.grid B h.data.c h.data.kinetic (Readout.reference h.data) hn j j
  have hg (x) : b.A (m.data W φ h.data.i s.grid j x) = d.b.A x :=
    m.same_start W φ h.data.i s.grid B h.data.c h.data.kinetic
      (Readout.reference h.data) hn j j le_rfl x
  have ha := Lens.Pin.tape (m.data_measurable W φ h.data.i s.grid j)
    (restore_measurable W) (m.restore_law W φ h.data.i s.grid j) d h.near q.short b hg F hm hp
  rw [Gauge.still,dif_pos h.pos]
  change (∫ x, F (Seed.View.observed (d.b.A x) Screen.iso Z) ∂supply P) = _
  simp only [fun x => Lens.seen d x h.near q.short he]
  rw [← ha]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  apply congrArg F
  have hh : (h.contact hj hy).s = Critical.Budget.a * Z := he
  rw [← Lens.seen d (restore W z) h.near q.short he, seen,
    ← Lens.seen (h.contact hj hy) z h.near q.short hh]
  rfl

end Gauge.Room

theorem Gauge.Shot.mid_average {w : Input} {p : Gauge W φ m B L}
    (b : p.Shot (-Critical.Budget.a*Z)) {f : Fourier → ℝ}
    (hf : Controlled L f) (h : p.Room w) :
    p.still Z f w = ∫ z, b.stillObserved (Lens.dampRate Z) f w z
      ∂(Seed.product P : Measure (ℕ → Ω)) := by
  simp_rw [b.still_eq _ _ h]
  exact h.mid_read b.bound b.arc hf

end Critical.Shield.Method.Vary
