import Critical.TangentSlotNearSchedule
import Critical.SpatialRestartRelaySupply
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartRelayProfileFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance restartRelayProfileSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance restartRelayProfileBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



/-- Polynomial control on the complete initial interval, with the bounds on the
two operator orders expressed in units of the observation radius. -/
theorem relay_profile (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (θ : ℝ) :
    ∃ o : ℕ, 1 ≤ o ∧ ∀ M : ℝ, ∀ᶠ N in atTop, ∀ {A C J : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), w ∈ Plate β J A →
    ∀ {j l : ℕ} (hj : j < Tangent.Radii.count N A θ), j ≤ pdepth θ 32 →
      l ∈ Set.Icc (level s N θ j) (level s N θ (j+1)) →
    ∀ {t : ℝ}, t ∈ s.grid.arc l → t ≤ Real.log (Tangent.Radii.radius N A θ (j+1)) →
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
    ∀ x : TangentV,
      let z := h.geometry d.fit hg hq
      let p := z.budget h.ready
      let X := Tangent.Match.trial a b p.g x
      let H := d.request p z.size x X j
      s.grid.t (l+1) ≤ 2*(Real.exp t)^2 ∧
      (∀ y, ‖(d.room.self_of_nhds.stage l).V y‖ ≤ A^o/(Real.exp t)^2) ∧
      H+‖kinetic (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).2.1‖ ≤ A^o*H ∧
      Even.Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (d.room.self_of_nhds.safe l)) 256
        (d.supplied X hj.le l) (A^o*H/(Real.exp t)^2) := by
  let r := 4*(pdepth θ 32+2)+5
  let b₀ := r+1
  obtain ⟨d₀,h₀'⟩ := relay_supply W φ m hB hp b₀ θ
  let o := (b₀+1)*5+4+1+d₀+b₀+1
  refine ⟨o,by unfold o;omega,?_⟩
  intro M
  obtain ⟨N₀,h₀''⟩ := eventually_atTop.1 (h₀' M)
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop q.setup.potential,
    eventually_ge_atTop (Room.startFactor B),eventually_ge_atTop (2:ℝ)]
    with N hn hq' hF ha A C J s w d hw j l hj hj' hl t ht hu hs hc h hg hq a b ha' hb x z p X H
  have hn' := d.fit.low
  have hA := s.pos
  have hA' := ha.trans hn'
  have h₁ : 1 ≤ A := by linarith only [hA']
  have ht₀ := s.startTime_pos
  have ht' := Real.exp_pos t
  have hl' := hl.2.trans_lt (d.level_open hj)
  have he := (d.nearFace_range h hj hl.1 hl' ht hu (hF.trans hn')).2
  rw [nearFace,if_pos hj'] at he
  change s.grid.t l ≤ A^r*s.grid.t 0 at he
  have hll : 1+q.setup.g ≤ 2 := by linarith only [q.setup.step,q.setup.small]
  have hlow : s.grid.t l ≤ (Real.exp t)^2 := by
    have hh := (s.grid.onArc hl'.le ht).before
    change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hh
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hh
  have hleft := (s.grid.step l hl').2
  have hframe : (1+q.setup.g)*s.grid.t l ≤ A^b₀ * s.grid.t 0 :=
    (mul_le_mul (hll.trans hA') he (s.grid.pos _).le hA.le).trans_eq (by
      unfold b₀; rw [pow_succ' A r, mul_assoc])
  have hv := hleft.trans hframe
  have ht₁ : (Real.exp t)^2 ≤ A^b₀*s.startTime := by
    have hu' := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    change Real.exp t^2 ≤ Real.exp (s.grid.logPoint (l+1))^2 at hu'
    rw [Mesh.logPoint,min_eq_left hl',Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
      Real.sq_sqrt (s.grid.pos _).le] at hu'
    simpa only [s.grid.start] using hu'.trans hv
  have hh : 0 ≤ H := request_pos (d:=d) p
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hj.le
  refine ⟨hleft.trans (mul_le_mul hll hlow (s.grid.pos _).le (by norm_num)),?_,?_,?_⟩
  · intro y
    refine ((d.room.self_of_nhds).bounded hl'.le y).trans ?_
    rw [div_le_div_iff₀ ht₀ (by positivity)]
    refine (mul_le_mul (hq'.trans hn') ht₁ (by positivity) hA.le).trans ?_
    rw [←mul_assoc,←pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by unfold o;omega)) ht₀.le
  · have hV : s.grid.t (level s N θ j + 1) ≤ A^b₀*s.grid.t 0 :=
      (s.grid.increasing (Nat.succ_le_succ hl.1) hl').trans hv
    have hX := d.trial_size hw hj (d.level_inside h hj) hV h hg hq ha' hb x
    change scaling w A (Tangent.Radii.radius N A θ 0) X *
      shortSize s (passing w A (Tangent.Radii.radius N A θ 0) X) ≤ A^((b₀+1)*5+4)*H at hX
    rw [short_scaling] at hX
    have he' : ‖kinetic (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).2.1‖ ≤
        A^((b₀+1)*5+4)*H := by
      refine le_trans ?_ hX
      unfold shortSize
      exact le_add_of_nonneg_left (by positivity)
    have hb' : (b₀+1)*5+4+1 ≤ o := by unfold o;omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ hb') hh)
    rw [pow_succ',mul_assoc]
    have hm := le_mul_of_one_le_left hh (one_le_pow₀ (n:=(b₀+1)*5+4) h₁)
    exact (add_le_add hm he').trans ((two_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right hA' (by positivity)))
  have hb₀ := h₀'' A (hn.trans hn') d hw hj hl.1 hl' hv hs hc h hg hq ha' hb x
  refine hb₀.mono ?_
  rw [div_le_div_iff₀ ht₀ (by positivity)]
  have he' : d₀+b₀+1 ≤ o := by unfold o;omega
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA'
    (pow_nonneg hA.le d₀)) hh) ht₁ (by positivity) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ he') hh) ht₀.le)
  rw [pow_succ',pow_add]
  ring


end Board
end Gauge
end Critical.Shield.Method.Vary
