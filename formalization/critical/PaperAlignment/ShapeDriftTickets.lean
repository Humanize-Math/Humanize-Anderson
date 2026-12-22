import PaperAlignment.ShapeDriftSelection
import PaperAlignment.ShapeDriftReceive
import Critical.TransitArcGreenCharges
import Critical.MeterSensorSignals
import PaperAlignment.ShapeSolveCoord

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeDriftTicketsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeDriftTicketsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeDriftTicketsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
local notation "Dᵣ" => UnitTorusDomain
local notation "Z₀" => (ℕ → Ω)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
open Shot.Thermal Shot Cubic.Warm
open scoped ComplexConjugate
variable {t : ℝ} {e r : ℕ}

local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "charge₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)
local notation "s₀" => (F₀.pinned rₛ)
local notation "zone" => Room.safe (h₀) (ind k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)

theorem drift_points (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F₀.pinned rₛ) w N θ M) {j l e r : ℕ} {a₁ L : ℝ} {E : Set (ℕ → Ω)}
      {X : TangentV} (hj : j < Tangent.Radii.count N A θ),
      w ∈ Plate β J A → Regime C N θ → e+1 ≤ 4*(r+2)+3 →
      (d.NoiseAgrees j ∧ d.RowSource hj.le e) →
      (d.NoiseAgrees (j+1) ∧ d.RowSource (k:=j+1) hj e) →
      ∀ p : PT,
      d.driftOldMajor (j:=j) (k:=j+1) hj.le hj X (j-r) p
        (sensorRadius (F₀.pinned rₛ) l) a₁ (Real.exp (L*A)) E →
      d.driftOldMajor (j:=j+1) (k:=j+1) hj hj X (j-r) p
        (sensorRadius (F₀.pinned rₛ) l) a₁ (Real.exp (L*A)) E →
      driftTicket d hj X l (j-r) (4*(r+2)+3) a₁ L E
        (driftEntry d hj (Nat.le_succ j) X p) ∧
      driftTicket d hj X l (j-r) (4*(r+2)+3) a₁ L E (driftEntry d hj (i:=j+1) le_rfl X p) := by
  obtain ⟨L,γ,hL,hγ,hp⟩ := Room.warm_legs q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 <|
    (point_pulse_price m L hγ).and ((shape_coord_small (W:=W) (B:=B) φ ψ m).and (annularGain_large 128))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (2*max φ.radius ψ.radius),
    eventually_ge_atTop m.d.φ.radius,eventually_ge_atTop m.dependency,
    eventually_ge_atTop (800:ℝ),count_length θ] with N hn hφ hm hdep hn' hlen
  intro A C J F₀ rₛ w d j l e r a₁ c E X hj hw hr he ha hb p hu hv
  obtain ⟨hd,hc,hg⟩ := h₀' A (hn.trans d.fit.low)
  have hc : d.Channels := hc (r:=rₛ) (s:=F₀.pinned rₛ) d.room.self_of_nhds
    ((show A/2 ≤ A by linarith only [F₀.pos]).trans hw.1) _
  have hn : ((j+1:ℕ):ℝ) ≤ A := (Nat.cast_le.mpr hj).trans (hlen d.fit)
  have ht {i : ℕ} (hi : i ≤ j+1) (h : d.NoiseAgrees i ∧ d.RowSource (hi.trans hj) e)
      (hu : d.driftOldMajor (k:=j+1) (hi.trans hj) hj X (j-r) p
        (sensorRadius (F₀.pinned rₛ) l) a₁ (Real.exp (c*A)) E) :
      driftTicket d hj X l (j-r) (4*(r+2)+3) a₁ c E
        (fun z => Reading.report (d.site (hi.trans hj)).positive
          (Move.current d (k:=j+1) (hi.trans hj) hj X z) p) := by
    let t := (F₀.pinned rₛ).scheduled d.fit d.small (hi.trans hj)
    have hsl := d.green_slender hn' (hi.trans hj)
    change Alarm.Thermal.Slender (- -Real.log (Tangent.Radii.radius N A θ i)) at hsl
    rw [neg_neg] at hsl
    have hleg := hp d.room.self_of_nhds t.bound t.arc hsl
    exact d.driftPoint_major (hi.trans hj) hj hg p hu (d.driftPoint_alternatives (hi.trans hj) hj hi
      hr hw hn (hφ.trans d.fit.low) (hm.trans d.fit.low) (hdep.trans d.fit.low)
      (by linarith only [(F₀.pinned rₛ).large]) hγ hL hleg hd hc h.1 he (by omega) h.2 X p)
  exact ⟨ht (Nat.le_succ j) ha hu,ht le_rfl hb hv⟩

open Clearing

theorem drift_tickets (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ)
    {θ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) (f n b : ℕ)
    (hη : historyExponent m+87 ≤ η) (hsep : 2 ≤ θ*b)
    (hf : 4*pointLag θ n b+3 ≤ f+2+2*(4*n)) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1}
      {w : Input} (d : Board (F.pinned rₛ) w A θ M) {C C₀ J : ℝ}
      {j l a o : ℕ} (hj : j < Tangent.Radii.count A A θ),
      w ∈ Plate β J A → Regime C₀ A θ → l ∈ between (F.pinned rₛ) A θ j →
      A^(f+2+2*(4*n))*F.grid.t 0 < F.grid.t (l+1) →
      pointLag θ n b ≤ a → pointPower (f+2+2*(4*n)) n (pointLag θ n b) ≤ a-pointLag θ n b →
      d.RowSource hj.le 3 → d.RowSource (k:=j+1) hj 3 →
      ∀ {ε D κ : ℝ}, 0 ≤ ε → FrozenWindow (F.pinned rₛ) (f+2+2*(4*n)) n 1 K η C ε D κ o →
      ∀ {E : Set (ℕ → Ω)} {u χ c L : ℝ}, historyExponent m+50 ≤ c → historyExponent m+44 ≤ L →
      d.FrozenSurvey (j+1) f n u χ c E →
      ∀ {X : TangentV} {H : ℝ}, 0 ≤ H →
      (∀ i, j-pointLag θ n b ≤ i → i ≤ j →
        (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X ≤ A^(pointLag θ n b)*H) →
      d.driftSlotReady X →
      let a₁ := A^(a+13)*H/scaling w A (Tangent.Radii.radius A A θ 0) X
      ∀ p : PT,
        driftTicket d hj X l (j-a) (4*(a+2)+3) a₁ L E (driftEntry d hj (Nat.le_succ j) X p) ∧
        driftTicket d hj X l (j-a) (4*(a+2)+3) a₁ L E (driftEntry d hj (i:=j+1) le_rfl X p) := by
  filter_upwards [driftPoint_near (K:=K) W φ ψ m B M θ (f+2+2*(4*n)) n b hη hsep hf,
    drift_points W φ ψ m B M θ,drift_slots W φ ψ m B M hθ ht,eventually_ge_atTop (Room.startFactor B)]
    with A hnear hp hfar hstart F rₛ w d C C₀ J j l a o hj hw hr hl hy hlag hpow h₁ h₂
      ε D κ he hp' E u χ c L hc hL hrep X H hH hscale hready a₁ p
  let s := F.pinned rₛ
  have hnoise (k : ℕ) (hk : k ≤ Tangent.Radii.count A A θ) : d.NoiseAgrees k :=
    (sensor_jets W (TwoLoop.Return.FinitePart.segment φ ψ rₛ.val rₛ.property) m B d.room.self_of_nhds (s.scheduled d.fit d.small hk).bound).2.2 _
  have hline : d.SensorLine := ⟨fun _ hl => d.room.self_of_nhds.rate_sensor hl,
    fun l hl => d.room.self_of_nhds.contact_sensor hl.le (s.grid.arc_right l)⟩
  have hlate : pointLag θ n b ≤ j := d.slot_late hr hj hl hstart hy hf
  have hpt {k : ℕ} (hk : j ≤ k) (hkj : k ≤ j+1) :
      d.driftOldMajor (hkj.trans hj) (k:=j+1) hj X (j-a) p
        (sensorRadius s l) a₁ (Real.exp (L*A)) E := by
    by_cases hclose : dist p.1 p.2 ≤ A^2*Tangent.Radii.radius A A θ k
    · have h₃ := hnear d hj hl hk hkj hr hlate hlag hpow hline d.sensor_signals he hp'
        hrep.compact hH hscale hready p hclose
      refine d.driftPoint_paid hr (hkj.trans hj) hj hkj (by omega) p hready.1
        hrep.measurable (hrep.tail.trans (Real.exp_le_exp.mpr ?_)) h₃ (Real.exp_le_exp.mpr ?_)
      · linarith only [mul_le_mul_of_nonneg_right hc s.pos.le]
      · exact mul_le_mul_of_nonneg_right hL s.pos.le
    have hσ : 0 < scaling w A (Tangent.Radii.radius A A θ 0) X := Shot.factor_pos _ _ _ _
    have hA := s.pos
    exact d.driftPoint_remote hr (hkj.trans hj) hj hkj (by omega) p (by unfold a₁;positivity)
      (Real.exp_pos _).le ((hfar d hw hr hready.1 (hkj.trans hj) X).2 p (lt_of_not_ge hclose))
  exact hp d hj hw hr (by omega : 3+1 ≤ 4*(a+2)+3) ⟨hnoise _ hj.le,h₁⟩
    ⟨hnoise _ hj,h₂⟩ p (hpt le_rfl (Nat.le_succ j)) (hpt (Nat.le_succ j) le_rfl)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
