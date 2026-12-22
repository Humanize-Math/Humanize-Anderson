import Critical.TangentDuoTurnFirst
import Critical.SpatialRestartOrbitTerminalTransfer
import Critical.TransitArcGreenRisk
import Critical.TangentDuoPanelSurvey

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnRiskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance turnRiskSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnRiskBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

private theorem turn_plate_entries (hc : Room.PlateEntries W φ m B J R C A)
    (hp : w ∈ Plate β J A) (hv : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hβ : β ≤ 1/100000000) (hA : 100 ≤ Real.log A) (hj : b.grid.atTime j ≤ -A/100)
    (l : ℕ) (hl : 0 < l) (p : Ends) :
    Bound (ν₀) l (fun z => physicalHeatSmoothedKernel (Green.cold (b.front j)) ((b.front j).field z) p)
      (OffBall.Source.Arc.weight (Real.exp (b.grid.atTime j)) p.1 p.2 *
        (C*OffBall.Source.Arc.Scale.price (-w.1) l/(Real.exp (b.grid.atTime j))^6)) := by
  have hf : -A ≤ b.grid.atTime 0 := by
    rw [b.grid.first]
    have hl := (b.grid.fit.brackets (Nat.zero_le _)).1
    rw [b.grid.fit.time_zero] at hl
    have hh : 2 ≤ Real.exp (Real.log A/100) := by
      linarith only [Real.add_one_le_exp (Real.log A/100),hA]
    rw [firstTime,Real.le_log_iff_exp_le (b.grid.fit.pos (Nat.zero_le _))]
    apply le_trans _ hl
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),Real.exp_add]
    exact mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
  have hx := hc (s:=s) le_rfl b.room hp hv (b.panel_bound hβ j) (s.flat_shot b.grid j).arc
    (hf.trans (b.grid.ordered (Nat.zero_le _))) hj l hl p
  convert hx using 4
  change Real.exp (- -b.grid.atTime j)^2 = Real.exp (b.grid.atTime j)^2
  rw [neg_neg]

private theorem turn_event (i : ℕ) {u κ : ℝ}
    (hu : (b.front (i+1)).S/(b.front i).S ≤ A^(1/10000:ℝ))
    (hf : h.Few ((level) (i+1)) 1 ρ)
    (ht : ∀ x : UnitTorus, (ν₀).real (b.turnHigh i κ x) ≤ u) (p : Ends) :
    (ν₀).real (b.turnFailure i κ p) ≤ 2*u + ρ := by
  obtain ⟨E,_,he,hz⟩ := hf p
  refine (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans ((add_le_add (ht _) (ht _)).trans_eq (two_mul _).symm))
    ((measureReal_mono ?_).trans he))
  intro z h
  by_contra hv
  rcases h with h|h
  · exact h (b.turn_ball i hu (hz z hv _ (.inl rfl)))
  · exact h (b.turn_ball i hu (hz z hv _ (.inr rfl)))

theorem turn_risk (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hC : 0 ≤ C) (hβ : β ≤ 1/100000000) :
    ∀ᶠ A in atTop, Room.PlateEntries W φ m B J R C A →
      ∀ {θ D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w} (b : FlatBoard h θ D₀),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {i : ℕ}, b.grid.atTime i ≤ -A/100 →
        (b.front i).S ≤ (b.front (i+1)).S →
        (b.front (i+1)).S/(b.front i).S ≤ A^(1/10000:ℝ) →
        h.Activation (s.grid.firstFace (b.grid.atTime (i+1))) (Real.exp (-(1/50)*A)) →
        ∀ p : Ends, (ν₀).real (b.turnFailure i g.κ p) ≤ greenRisk A A := by
  filter_upwards [g.pressure_tail (μ:=(Seed.product P : Measure (ℕ → Ω))) hC,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
    Room.rare_window q 1 (by norm_num : (0:ℝ) < 1/50)] with A ht hA hr
  intro hc θ D₀ w s h b hp hv i hi hl hu ha p
  have hh := (s.flat_shot b.grid (i+1)).bound
  have hf := h.few hh ha (Real.exp_pos _).le 1
    (hr ((Nat.cast_le.mpr hh).trans s.grid.count))
  refine b.turn_event i hu hf ?_ p
  intro x
  have hu' : Real.exp (-(b.front (i+1)).s) ≤ 1 := by
    change Real.exp (- -b.grid.atTime (i+1)) ≤ 1
    rw [neg_neg,Real.exp_le_one_iff]
    exact (b.grid.interval _).2.trans (by nlinarith only [q.beta,s.pos])
  have he := ht hp.1 (Real.exp_pos (b.grid.atTime i)) (a:=b.front (i+1)) (b:=b.front i)
    (h.true_arc_time (s.flat_shot b.grid i).bound (s.flat_shot b.grid i).arc) hu' hl hu
    (b.turn_plate_entries hc hp hv hβ hA hi _
      (Nat.mul_pos (by decide : 0 < 2) (Green.orderAt_pos (s.pos.trans_le hp.1)))) x
  rwa [show Real.exp (-(b.front (i+1)).s) = Real.exp (b.grid.atTime (i+1)) from
    congrArg Real.exp (neg_neg _)] at he

theorem turn_activated {u₁ : ℝ}
    (hs : PanelSurvey h o n u₀ χ u₁ E)
    (hmask : ∀ l < s.grid.k, ∀ z, h.mask l z = h.frozenMask l z)
    (hi : s.grid.t ((level) (i+1)) ≤ A^o*s.grid.t 0) :
    h.Activation ((level) (i+1)) (Real.exp (-(1/50)*A)) := by
  intro l hl k
  have hl' := hl.trans_le (s.flat_shot b.grid (i+1)).bound
  have hr := hs.active l hl' ((s.grid.increasing hl (s.flat_shot b.grid (i+1)).bound).trans hi) k
  rw [h.frozenCell_eq,← funext (hmask l hl'),←h.alarmCell_eq,Room.alarmCell,m.readMask_real] at hr
  exact hr

theorem turn_initial_time (o : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ},
      (Real.exp (b.grid.atTime i))^2 ≤ A^o*s.startTime → b.grid.atTime i ≤ -A/100 := by
  have he := (isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.eventually
      (ge_mem_nhds (show (0:ℝ) < 1/((o:ℝ)+1) by positivity))
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with A he ha s w h θ D₀ b i ht
  have hA := s.pos
  have hB := (s.start 0).hb
  have hm : s.startTime ≤ Real.exp (-2*A) := by
    rw [Gauge.startTime,Seed.micro,record_length]
    refine (div_le_self (Real.exp_pos _).le (by linarith only [hB])).trans ?_
    rw [Real.exp_le_exp]
    linarith only [Nat.lt_floor_add_one A]
  have hh := ht.trans (mul_le_mul_of_nonneg_left hm (pow_nonneg hA.le _))
  rw [Real.rpow_one,div_le_div_iff₀ hA (by positivity)] at he
  rw [sq,← Real.exp_add,show A^o = Real.exp ((o:ℝ)*Real.log A) by rw [Real.exp_nat_mul,Real.exp_log hA],
    ← Real.exp_add,Real.exp_le_exp] at hh
  linarith only [he,hh,hA,Real.log_nonneg ha]

theorem turn_low (hβ : β ≤ 1/100000000)
    (hu : (b.front (i+1)).S/(b.front i).S ≤ A^(1/10000:ℝ))
    (ht : (Real.exp (b.grid.atTime i))^2 ≤ A^o*s.startTime) :
    s.grid.t ((level) (i+1)+1) ≤ A^(o+2)*s.grid.t 0 := by
  have hu' := (div_le_iff₀ (b.front i).positive).mp
    (hu.trans (Real.rpow_le_self_of_one_le b.grid.fit.positive.le (by norm_num)))
  have he : (b.front i).S = (Real.exp (b.grid.atTime i))^2 := by
    rw [b.front_time,two_mul,Real.exp_add,sq]
  rw [he] at hu'
  have ht' := (b.front_before (i+1)).trans
    (hu'.trans (mul_le_mul_of_nonneg_left ht s.pos.le))
  rw [s.grid.start]
  refine (s.grid.step _ (b.panel_bound hβ (i+1))).2.trans
    ((mul_le_mul ?_ ht' (s.grid.pos _).le s.pos.le).trans_eq ?_)
  · linarith only [s.large,q.setup.step,q.setup.small]
  rw [pow_add]
  ring

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
