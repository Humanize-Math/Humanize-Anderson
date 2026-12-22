import Critical.TangentSlotMajor
import Critical.TangentSlotCutPay
import Critical.AnnulusFrozenSandwich
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPaidSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPaidBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
variable {S : Set (ℕ → Ω)} {a b L E t : ℝ} 

theorem paused_measurable (hk : k ≤ endIndex) (X : TangentV) (hi : i < s.grid.k)
    (x : UnitTorus × UnitTorus) :
    AEStronglyMeasurable (frozenEntry s i 1 (d.frozenOld hk X hi) x)
      ((ν₀).restrict ((h₀).frozenSafe i)) := by
  have hT : AEStronglyMeasurable (d.frozenOld hk X hi)
      ((ν₀).restrict ((h₀).frozenSafe i)) :=
    (d.motion ((pause_le s N θ k i).trans hk) X).frozen_sandwich_meas d.room
      (passing w A (r₀) X) hi le_rfl
  refine (frozenEntry_meas (σ:=1) (s:=s) (i:=i) hT.stronglyMeasurable_mk x).aestronglyMeasurable.congr ?_
  filter_upwards [hT.ae_eq_mk] with z hz
  unfold frozenEntry
  rw [←hz]

theorem paused_bill (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (hi : i < s.grid.k) (hw : w ∈ Plate β J A)
    (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*s.grid.t (i+1) ≤ s.grid.t (l+1))
    (hA : 32770 ≤ A) (hh : SlotSize ((h₀).frozenFace hi) (size₀) (Real.exp A^21) E)
    (hc : 0 ≤ c) (h₁ : d.FrozenHigh X 256 (σ₀) c)
    (h₂ : 2*(4096*(Real.exp A^21)^11*Real.sqrt E)*Real.exp ((c+3)*A) +
      4*Real.exp ((c+220)*A)*Real.exp (-(4*(c+64)*A)) ≤ Real.exp (-15*A))
    (hS : MeasurableSet S) (he : S ⊆ (h₀).safe i)
    (hr : (ν₀).real Sᶜ ≤ Real.exp (-256*(4*(c+64)*A)))
    (hb : Real.exp ((c+220)*A) ≤ b)
    (x : UnitTorus × UnitTorus) (hT : 1 ≤ t)
    (h₃ : Capped ((ν₀).restrict S) 128 (frozenEntry s i 1 (d.frozenOld hk X hi) x) (t*a)) :
    Bill W (sensorRadius s l) a b (Real.exp (-15*A)) 1
      (fun z => t⁻¹*S.indicator (frozenEntry s i 1 (d.frozenOld hk X hi) x) z) := by
  let Y := frozenEntry s i 1 (d.frozenOld hk X hi) x
  let L := 4096*(Real.exp A^21)^11*Real.sqrt E
  let U := (OffBall.rawInfo W (testing (sensorRadius s l) x.2)).le
  have h₄ := Twin.first ν₀ U
  have h₅ := Twin.second ν₀ U
  obtain ⟨V,hV,hv⟩ := d.paused_amplitude ((pause_le s N θ k i).trans hk) hi
    (by linarith only [hA]) hc h₁
  have hM : AEStronglyMeasurable Y ((ν₀).restrict S) :=
    (d.paused_measurable hk X hi x).mono_measure (Measure.restrict_mono
      ((hs.safe hi.le).symm ▸ he) le_rfl)
  have hy : Bound ν₀ 256 (S.indicator Y) (Real.exp ((c+220)*A)) := by
    refine Bound.indicator ((hV.mono_measure Measure.restrict_le_self).weighted
      (by positivity : 0 ≤ 96*(Real.exp A^21)^10) hM ?_ |>.mono
      (slot_moment_loss (by linarith only [hA]))) hS
    filter_upwards [ae_restrict_of_ae hv] with z hz
    unfold Y
    rw [d.frozen_evaluation]
    exact (hh.absolute _ _ _ _ _).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have hc' : 0 ≤ L := by unfold L; positivity
  have hd' : ∀ᵐ z ∂Twin.law ν₀ U, z.1 ∈ S → z.2 ∈ S →
      ‖Y z.1-Y z.2‖ ≤ L*(‖V z.1‖+‖V z.2‖) := by
    filter_upwards [d.paused_entry hd hs hk X hi hw nh hB hφ hm ha hf ht hA hh x,
      h₄.quasiMeasurePreserving.ae hv,h₅.quasiMeasurePreserving.ae hv] with z hz hu ho hp hq
    refine (hz (he hp) (he hq)).trans (mul_le_mul_of_nonneg_left ?_ hc')
    refine le_trans ?_ (add_le_add hu ho)
    linarith only [norm_nonneg (kinetic (v₀).2.1)]
  obtain ⟨hx₁,hx₂,hx₃⟩ := Twin.paid_cut h₄ h₅ hS hT hy hV hc' hr hd' h₃
  exact local_bill (W:=W) (x:=x.2) hx₁ (hx₂.mono hb) (hx₃.mono h₂)

end Board
end Gauge
end Critical.Shield.Method.Vary
