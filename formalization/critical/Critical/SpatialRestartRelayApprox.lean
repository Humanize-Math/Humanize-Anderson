import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelayMark
import Critical.SpatialRestartRelayDiff
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayApproxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relayApproxSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayApproxBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

def relayPrice (a : PulseLensCharges q) (A c H s r Y R : ℝ) :=
  liveError A c H (a.D+a.L) a.γ a.T a.ε s (r^2) +
    (r^2)^3 * legCost a.hκ a.L r s Y R

theorem relay_approx (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hv : d.Scalable X H c)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hil : indices i ≤ indices k) (p : Ends)
    {Q : Set Z₀} (hQ : MeasurableSet Q)
    (hsafe : Q ⊆ (h₀).safe (indices k))
    (hrest : ∀ z ∈ Q, ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
       Rest (h₀) (indices i) (indices k) x (A^2*rad k) z)
    (hu : rad k ≤ 1) {D T γ ε L κ : ℝ}
    (hD : 0 ≤ D) (hg : 0 < γ) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hp : ∀ z x, WarmLeg (d.site hk) z x A T ε)
    (hf : ∀ x z, LocalLeg (warm_pos (d.site hi).positive)
      (chilled (d.site hk) (d.site hi) x z) x (rad k) κ (L/(d.site hi).S^2))
    (hpatch : ∀ {x z}, Rest (h₀) (indices i) (indices k) x (A^2*rad k) z →
      let a := d.site hk
      let b := d.site hi
      ‖returned a b z (normalPulse a x) - chilled a b x z‖ ≤
        D*A/b.S^2*Real.exp (-(γ*A^2))) :
    let a := d.site hk
    let b := d.site hi
    let g := d.traceEntry hi hj X (chilled a b p.1) (chilled a b p.2)
    Capped ((ν₀).restrict Q) 128 (fun z =>
      Reading.report a.positive (d.current hk hj X z) p - ((a.S^3:ℝ):ℂ)*g z)
      (liveError A c H (D+L) γ T ε b.S ((rad k)^2)) := by
  intro a b g
  let f := fun x z => returned a b z (normalPulse a x)
  have hm : (ν₀).restrict Q ≤ ν₀ := Measure.restrict_le_self
  have hh (x : UnitTorus) (hx : x ∈ ({p.1,p.2}:Set UnitTorus)) :
      ∀ᵐ z ∂(ν₀).restrict Q, ‖chilled a b x z‖ ≤ (D+L)*A/b.S^2 ∧
        ‖f x z - chilled a b x z‖ ≤ (D+L)*A/b.S^2*Real.exp (-(γ*A^2)) := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    have ha := s.pos
    have hh := hpatch (hrest z hz x hx)
    constructor
    · exact ((hf x z).bound (d.fit.pos hk) hu hκ.le).trans (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left hD).trans (le_mul_of_one_le_right (add_nonneg hD hL)
          (by linarith only [s.large]))) (sq_nonneg _))
    exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) ha.le) (sq_nonneg _))
      (Real.exp_pos _).le)
  have hp₁ := hh p.1 (by simp)
  have hp₂ := hh p.2 (by simp)
  have hc := hv.live_dist hi hj hr hβ hg hm (F:=f p.1) (G:=f p.2)
    (F':=chilled a b p.1) (G':=chilled a b p.2) hp₁ hp₂
  have hsk : a.S = (rad k)^2 := by
    change Real.exp (- -Real.log (rad k))^2 = _
    rw [neg_neg,Real.exp_log (d.fit.pos hk)]
  have sk := s.scheduled d.fit d.small hk
  have ht' := d.relay_change hd hs hi hj hv hil sk.bound sk.arc p hp hm
    ((ae_restrict_mem hQ).mono fun z hz => by
      refine ⟨hsafe hz,?_⟩
      change Rest (h₀) _ _ _ (A^2*Real.exp (Real.log (rad k))) z
      rw [Real.exp_log (d.fit.pos hk)]
      exact hrest z hz p.2 (by simp))
  rw [← hsk]
  refine (hc.sub ht' (by decide)).major ?_
  exact .of_forall fun z => by
    rw [report_normal, d.relay_regroup hi hk hj X p z,←mul_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg a.positive.le 3)]
    have he : a.S ≤ 1 := hsk.trans_le (pow_le_one₀ (d.fit.pos hk).le hu)
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ a.positive.le he)).trans_eq ?_
    exact congrArg norm (sub_right_comm _ _ _)

end Board
end Gauge
end Critical.Shield.Method.Vary
