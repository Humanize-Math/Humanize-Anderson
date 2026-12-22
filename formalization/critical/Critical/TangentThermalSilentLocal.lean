import Critical.TangentThermalSilentPoint
import Critical.TangentThermalSilentBudget
import Critical.TangentThermalSilentHold
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSilentLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

open scoped ComplexConjugate
local notation "ν" => (volume : Measure UnitTorus)
variable {x x' : UnitTorus}
local notation "Dᵣ" => UnitTorusDomain

local instance thermalSilentLocalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance thermalSilentLocalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {γ t c' : ℝ} {D : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rough_change (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hp : (h₀).Port hl ht γ) (V : Z₀ → Op) (z : ℕ → Ω) (p : Ends) :
    ‖Shot.changeJet ((h₀).contact hl ht) 0 V p z‖ ≤ Real.exp A^14*‖V z‖ := by
  rw [Shot.changeJet,Pi.zero_apply,sub_zero]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hp.bounded z p.1)
    (((V z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hp.bounded z p.2)
      (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- The probability loss applies only to the raw, full operator. The
directional row and the localized quartic bound are used on the complement. -/
theorem local_change (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : Ends) (hg : d.ThermalRadii hk i l D (nullRadius s l))
    (hγ : 0 ≤ γ) (hp : (h₀).Port hl ht γ)
    (hY : Bound ν₀ 128 (fun z => scaling w A (r₀) X * d.hitSum hk X i D p.2 z)
      (A^o*H))
    (hV : d.Scalable X H c)
    (hU : ∀ z, ‖(h₀).jointRate (π₀) l z‖ ≤ Real.exp (c'*A))
    {E : Set (ℕ → Ω)} (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-128*((|c|+16)*A)))
    (ha : ∀ᵐ z ∂(ν₀).restrict ((h₀).safe l), z ∉ E →
      (h₀).frozenGood l z ∧ (h₀).frozenNoise (π₀) l z = (h₀).jointRate (π₀) l z ∧
      (h₀).EnergyBound (π₀) l (silentSize A) z ∧
      HeatCharge ((h₀).contact hl ht) z s.startTime A (silentSize A) heatConst) :
    Capped ((ν₀).restrict ((h₀).safe l)) 16
      (Shot.changeJet ((h₀).contact hl ht) 0 (d.changeResponse X (hi.trans hk) hk l) p)
      (linePrice q l (silentSize A) (silentSize A)/(radiusTime t)^3*(A^o*H) +
        3*gateError A γ * (2*(Real.exp (c*A)*H) + Real.exp (c'*A)*(A^o*H)) +
        Real.exp A^14*(2*(Real.exp (c*A)*H)*Real.exp (-(7*((|c|+16)*A))))) := by
  let a := (h₀).contact hl ht
  have hS : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have h₁ : s.grid.t l ≤ a.S := (s.grid.onArc hl ht).before
  have hu : a.S ≤ 1 := (h₀).observation_time hl ht
  have hc : 1 ≤ silentSize A := Real.one_le_exp_iff.mpr (by have := s.pos;positivity)
  have hy : ∀ᵐ z ∂ν₀, 0 ≤ scaling w A (r₀) X*d.hitSum hk X i D p.2 z := by
    filter_upwards [d.slice_bound hk X i D p.2] with z hz
    exact mul_nonneg (Shot.factor_pos _ _ _ _).le ((norm_nonneg _).trans hz)
  have hx : 0 ≤ 3*gateError A γ := mul_nonneg (by norm_num) (gateError_nonneg _ _)
  have hL : 0 ≤ linePrice q l (silentSize A) (silentSize A)/(radiusTime t)^3 := by
    have hβ := q.beta
    have hM := q.setup.nonneg
    have hK := heat_const_nonneg
    have hP := Alarm.Mass.pos t
    unfold linePrice silentSize
    positivity
  refine silent_moment hY (hV.change128 (hi.trans hk) hk hl) hm he hy ?_
    (fun z => d.rough_change hl ht hp _ z p) hL hx (Real.exp_pos _).le (by positivity)
  filter_upwards [ha,ae_restrict_of_ae hy,ae_restrict_of_ae
    (d.point_silent hk X hi hl ht hn p hg hγ hp)] with z hz hy' hh he'
  obtain ⟨hF,hR,hE,hC⟩ := hz he'
  have hg' := d.heat_line_bound a p z hE hl (Nat.floor_le s.pos.le) hn h₁ hu hc
    (zero_le_one.trans hc) hC hR
  rw [hS] at hg'
  exact (hh hF hR).trans (add_le_add (mul_le_mul_of_nonneg_right hg' hy')
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hU z) hy')) hx))

end Board
end Gauge
end Critical.Shield.Method.Vary
