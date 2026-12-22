import Critical.TangentSlotPaid
import Critical.SpatialRestartDepth
import Critical.SpatialWindowRelax
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSievedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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

local instance slotSievedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotSievedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

open Alarm.OffBall.Collar

local notation "window₀" => A^4*(t₀)


open Shot
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "size₀" => A^3*(t₀)
variable {E : Set (ℕ → Ω)} {a b L ε χ γ : ℝ} {D lo f : ℕ}

def slotSafe (d : Board s w N θ M) (k : ℕ) (E : Set (ℕ → Ω)) :=
  d.room.self_of_nhds.frozenSafe (level s N θ k) \ E

/-- Only the size of the discounted physical read is needed. It has no
dependence requirement and no separate rare-event moment condition. -/
def StoppedMoment (hk : k ≤ endIndex) (X : TangentV) (l f n : ℕ) (a χ : ℝ)
    (E : Set (ℕ → Ω)) :=
  ∀ i, i < l → ∀ hi : i < s.grid.k, A^f*s.grid.t (i+1) ≤ s.grid.t (l+1) →
    s.grid.t (l+1) ≤ A^(f+2+2*(4*n))*s.grid.t (i+1) →
    ∀ x, Capped ((ν₀).restrict (d.slotSafe k E)) 128 (frozenEntry s i 1 (d.frozenOld hk X hi) x)
      (strip χ A*a)

theorem stopped_rows (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (hl : l < level s N θ k) (hw : w ∈ Plate β J A)
    (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (hf : 60 ≤ f) (hA : 32770 ≤ A)
    (hh : ∀ {i} (hi : i < s.grid.k), 9*(256*(A^3*Real.sqrt (s.grid.t (i+1)))) ≤ 1 →
      SlotSize ((h₀).frozenFace hi) (A^3*Real.sqrt (s.grid.t (i+1))) (Real.exp A^21) ε)
    (hc : 0 ≤ c) (h₁ : d.FrozenHigh X 256 (σ₀) c)
    (h₂ : 2*(4096*(Real.exp A^21)^11*Real.sqrt ε)*Real.exp ((c+3)*A) +
      4*Real.exp ((c+220)*A)*Real.exp (-(4*(c+64)*A)) ≤ Real.exp (-15*A))
    (hE : MeasurableSet E)
    (hr : (ν₀).real (d.slotSafe k E)ᶜ ≤ Real.exp (-256*(4*(c+64)*A)))
    (hb : Real.exp ((c+220)*A) ≤ b) (hχ : 0 < χ)
    (h : d.StoppedMoment hk X l f n a χ E) :
    d.EarlierRows hk X l f n lo D a b χ E := by
  intro i hi hi' ht ht' σ x
  let S := d.slotSafe k E
  let Y := frozenEntry s i 1 (d.frozenOld hk X hi') x
  let Z := fun z => (strip χ A)⁻¹*S.indicator Y z
  have hk' := (s.scheduled d.fit d.small hk).bound
  have hQ := (h₀).frozenSafe_meas hk'
  have hS : MeasurableSet S := hQ.diff hE
  have he : S ⊆ (h₀).safe i := by
    rw [← hs.safe hi'.le]
    exact fun _ hz => (h₀).frozen_later (hi.trans hl).le hz.1
  have hσ : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hT : 1 ≤ strip χ A :=
    Real.one_le_exp_iff.mpr (mul_nonneg (half_pos (offset_pos hχ)).le s.pos.le)
  have hu := d.paused_bill hd hs hk hi' hw nh hB hφ hm ha hf ht hA
    (hh hi' (slot_mini hA (hl.trans_le hk') hf ht)) hc h₁ h₂ hS he hr hb x hT
    (h i hi hi' ht ht' x)
  refine ⟨Z,⟨Z,_,hu,⟨d.nullList hk X lo D⟩,.of_forall fun _ => by simp⟩,?_⟩
  filter_upwards [ae_restrict_mem hQ] with z hz hnot
  have hzs : z ∈ S := ⟨hz,hnot⟩
  have ht' : 0 < strip χ A := zero_lt_one.trans_le hT
  have hh : frozenEntry s i σ (d.frozenOld hk X hi') x z = σ*Y z := by
    unfold Y frozenEntry
    rw [one_mul,mul_assoc]
  unfold Z
  rw [hh,norm_mul,Real.norm_of_nonneg hσ.le,indicator_of_mem hzs,norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht'.le),mul_assoc σ,mul_inv_cancel_left₀ ht'.ne']

end Board
end Gauge
end Critical.Shield.Method.Vary
