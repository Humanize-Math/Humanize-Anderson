import Critical.TangentSlotSampleTwin
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotProxyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotProxySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotProxyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)

variable {ρ : ℝ}

def PulseProximity (hk : k ≤ endIndex) (X : TangentV) (ρ e : ℝ) :=
  ∀ (t : PT) (x : UnitTorus), dist t.2 x ≤ ρ/4 →
    ∃ Z : (ℕ → Ω) × (ℕ → Ω) → ℝ,
      Bound (twins W (Metric.closedBall x ρ)) 128 Z e ∧
        ∀ᵐ z ∂twins W (Metric.closedBall x ρ), z.1 ∈ ((h₀).safe (level s N θ k)) → z.2 ∈ ((h₀).safe (level s N θ k)) →
          ‖d.sampleEntry hk X t z.1 - d.sampleEntry hk X t z.2‖ ≤
            scaling w A (r₀) X * ‖Z z‖

theorem proxy_price (g : Regime C N θ) (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (hw : w ∈ Plate β J A)
    (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (ht : A^11*(t₀) ≤ ρ) (hA : 32770 ≤ A)
    {E L : ℝ} (hh : SlotSize (d.site hk) (size₀) L E) (hc : 0 ≤ c)
    (h₁ : d.FrozenHigh X 256 (σ₀) c)
    (h₂ : 2*(4096*L^11*Real.sqrt E)*Real.exp ((c+3)*A) ≤ Real.exp (-40*A)) :
    d.PulseProximity hk X ρ (Real.exp (-40*A)) := by
  intro t x hx
  let R := 4096*L^11*Real.sqrt E
  let U := (OffBall.rawInfo W (Metric.closedBall x ρ)).le
  have h₄ := Twin.first ν₀ U
  have h₅ := Twin.second ν₀ U
  have hi := (d.scheduled_radius g hk).1
  obtain ⟨V,hV,hv⟩ := d.paused_amplitude hk hi (by linarith only [hA]) hc h₁
  have hR : 0 ≤ R := by have := hh.large; unfold R; positivity
  have hσ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hb := (((hV.lift _ h₄).norm.add (hV.lift _ h₅).norm (by decide)).limit
    (by decide : 128 ≤ 256)).scale R
  rw [Real.norm_of_nonneg hR] at hb
  refine ⟨_,hb.mono ((le_of_eq ?_).trans h₂),?_⟩
  · unfold R; ring
  filter_upwards [d.sample_twins (X:=X) g hd hs hk hw nh hB hφ hm ha ht hA hh t x hx,
    h₄.quasiMeasurePreserving.ae hv,h₅.quasiMeasurePreserving.ae hv] with z hz hu ho hp hq
  change _ ≤ (σ₀)*‖R*(‖V z.1‖+‖V z.2‖)‖
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R*(‖V z.1‖+‖V z.2‖))]
  refine (hz hp hq).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hR) hσ.le)
  refine le_trans ?_ (add_le_add hu ho)
  linarith only [norm_nonneg (kinetic (v₀).2.1)]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem proxy_decay {γ : ℝ} (hc : 61 ≤ c) (hg : 0 < γ) :
    ∀ᶠ A in atTop, 2*(4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*A^3))))*
      Real.exp ((c+3)*A) ≤ Real.exp (-40*A) := by
  filter_upwards [Shot.slot_charge (c:=c+25) (by linarith only [hc]) hg] with A h
  apply le_of_mul_le_mul_right _ (Real.exp_pos (25*A))
  rw [mul_assoc, ←Real.exp_add,←Real.exp_add,show -40*A+25*A = -15*A by ring,
    show (c+3)*A+25*A = (c+25+3)*A by ring]
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

end Board
end Gauge
end Critical.Shield.Method.Vary
