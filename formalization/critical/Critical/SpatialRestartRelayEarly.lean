import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelaySlot
import Critical.SpatialRestartRelayTrack
import Critical.SpatialRestartRelayDiscount
import Critical.SpatialRestartRelayOutage
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayEarlyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance relayEarlySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayEarlyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot


def relayWindow (X : TangentV) (hj : j ≤ endIndex) (H L : ℝ) : Prop :=
  let a := d.site hj
  (∀ z, ‖a.b.V z‖ ≤ L/a.S) ∧
  H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ L*H ∧
  Capped ((ν₀).restrict ((h₀).safe (indices j))) 256 (d.supplied X hj (indices j)) (L*H/a.S)

variable {d}
theorem relay_low (a : PulseInitial q) {o : ℕ}
    (ho : 1 ≤ o) (hb : 0 < B) (hH : 0 < H)
    (hj : j < endIndex)
    (hh : d.relayWindow X hj.le H (A^o)) (hc : a.C ≤ A)
    (hs : Alarm.Thermal.Slender (rtime j))
    (hd : DecisionJets W φ m B) (hd' : d.DecisionSignals)
    (h : Regime C N θ) (hw : w ∈ Plate β J A)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ M*Real.log N) (hr : 15*(M*Real.log N) ≤ A^3)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) (hp : SharedPrefix W (indices j) (testing (size) x) μ)
    (p : Ends) (hx : NearPair x p (3/2*(M*Real.log N*rad j)))
    (hR : a.C ≤ M*Real.log N)
    (hbad : 2*(ν₀).real ((h₀).safe (indices j) \ d.relayCalm j x) ≤ Real.exp (-A/80)) :
    let S := (d.site hj.le).S
    let P₀ := 12*(A^o)^2
    let D := A^o * H/S
    let E := Real.exp (-(a.γ*(M*Real.log N)))
    Capped (μ.restrict ((h₀).safe (indices j) ×ˢ (h₀).safe (indices j))) 128
      (d.reportDelta hj.le hj.le X p)
      (2*((S^3*earlyCost P₀ E S)*(2*D))+2*(4*P₀^2*S*(2*D)*Real.exp (-(A/(80*256))))) := by
  intro S P₀ D E
  let S₁ := (h₀).safe (indices j)
  let Q := d.relayCalm j x
  let R := M*Real.log N*rad j
  have hr' := d.fit.pos hj.le
  have h₁ : 2 ≤ M*Real.log N := by linarith only [hM,φ.radius_nonneg,m.d.φ.radius_nonneg]
  have h₂ : 0 < R := mul_pos (zero_lt_two.trans_le h₁) hr'
  have hS : 0 < S := (d.site hj.le).positive
  have hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ (d.site hj.le).S*D := by
    refine le_trans ((le_add_of_nonneg_left hH.le).trans hh.2.1) ?_
    change A^o * H ≤ S*(A^o * H/S)
    rw [mul_div_cancel₀ _ hS.ne']
  have hP : 1 ≤ A^o := one_le_pow₀ (by linarith only [s.large])
  have hP' : 1 ≤ P₀ := by unfold P₀; linarith only [one_le_pow₀ (n:=2) hP]
  have hm' : M*Real.log N = R/Real.exp (rtime j) := by
    rw [Real.exp_log hr']
    exact (mul_div_cancel_right₀ _ hr'.ne').symm
  let v := s.scheduled d.fit d.small hj.le
  obtain ⟨hl,hu⟩ := a.leg (h₀) v.bound v.arc hs h₂ hP
    (hc.trans (le_self_pow₀ (by linarith only [s.large]) (Nat.ne_of_gt ho)))
    (hR.trans_eq hm') hh.1
  have he : initialError a.γ R (rtime j) = E := by unfold initialError;rw [←hm']
  have he₀ : 0 ≤ E := (Real.exp_pos _).le
  have he₁ : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg a.pos.le (zero_le_two.trans h₁)))
  have hleg (z : Z₀) (y : UnitTorus) :
      EarlyLeg (d.site hj.le) z (normalPulse (d.site hj.le) y) y (initialRadius R) P₀ E := by
    rw [←he]
    exact hl z y
  have ht := d.relay_initial_bound hj.le X (zero_le_one.trans hP') hv hh.2.2 hleg p
  have hq := d.relayCalm_meas hj.le x
  have hj' := (h₀).safe_meas v.bound
  let F := fun z => Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z) p
  refine relay_failure (F:=F) hp.left hp.right hj' hq hbad ?_
    (fun ν hν hsmall => relay_curtail ht hν hsmall)
  have hc' : Capped ((ν₀).restrict S₁) 128 (d.supplied X hj.le (indices j)) D := by
    have hc₀ := hh.2.2.short Set.univ (K:=0) (by
      rw [mul_zero,Real.exp_zero,Measure.real_def,Measure.restrict_apply_univ]
      exact measureReal_le_one)
    rw [Measure.restrict_univ,neg_zero,Real.exp_zero,mul_one] at hc₀
    exact hc₀
  have hT := hc'.mono_measure (Measure.restrict_mono (show Q ⊆ S₁ from fun _ hz => hz.1) le_rfl)
  refine d.relay_initial_difference hj.le X hP' he₀ he₁ hv hq hT hleg hp.left hp.right p ?_
  filter_upwards [d.read_finish hd hd' h hb hj X hw hM hr hB hφ hm ha x hp] with z hz hz₁ hz₂
  have hz' := hz hz₁.1 hz₂.1 hz₁.2 hz₂.2
  have sub (y : UnitTorus) (hy : dist y x ≤ 3/2*R) {r : ℝ} (hd : r ≤ R/5)
      (u : UnitTorusDomain) (h₀' : Screen.Supported u (testing r y)) :
      Screen.Supported u (testing ((size)/5) x) := by
    have hsize : (size) = 15*R := by unfold R;ring
    filter_upwards [h₀'] with v hv' hv''
    refine hv' (fun h => hv'' ?_)
    change dist v y ≤ r at h
    change dist v x ≤ (size)/5
    exact (dist_triangle _ y _).trans (by linarith only [hsize,h₂,h,hy,hd])
  have hcmp (y : UnitTorus) (hy : dist y x ≤ 3/2*R) :
      let b := d.site hj.le
      ‖b.G z.1 (normalPulse b y)-b.G z.2 (normalPulse b y)‖ ≤ E/b.S := by
    rw [←he]
    exact hu (x:=y) (y:=y) (by rw [dist_self];positivity)
      (fun u hv' => (hz' u (sub y hy le_rfl u hv')).1)
  exact ⟨hcmp _ hx.1,hcmp _ hx.2,fun u hu' =>
    (hz' u (sub p.2 hx.2 (by unfold initialRadius;linarith only [h₂]) u hu')).2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
