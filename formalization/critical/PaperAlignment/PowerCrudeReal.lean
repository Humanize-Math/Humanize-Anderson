import PaperAlignment.PowerCrudeAll
noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory
variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]

def BoundUpTo (μ : Measure α) (p : ℝ) (F : α → V) (H : ℝ) : Prop :=
  0 ≤ H ∧ ∀ r : ℝ, r ≤ p → MemLp F (ENNReal.ofReal r) μ ∧
    eLpNorm F (ENNReal.ofReal r) μ ≤ ENNReal.ofReal H

theorem Bound.up_to {μ : Measure α} [IsProbabilityMeasure μ] {p : ℝ} {k : ℕ}
    {F : α → V} {H : ℝ} (h : Bound μ k F H) (hk : p ≤ k) :
    BoundUpTo μ p F H := by
  refine ⟨h.pos,fun r hr => ?_⟩
  have hh : ENNReal.ofReal r ≤ k := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hr.trans hk)
  have he := (eLpNorm_le_eLpNorm_of_exponent_le hh h.measured).trans h.upper
  exact ⟨⟨h.measured,he.trans_lt ENNReal.ofReal_lt_top⟩,he⟩
end Critical.Tangent.Even

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcRealFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



def AllPointOrders (X : TangentV) (p : ℝ) (D : ℝ) : Prop :=
  ∀ {k} (hk : k ≤ endIndex) {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
    BoundUpTo ν₀ (2*p) (d.rawDerivative hk X hj ht) D ∧
    ∀ x, BoundUpTo ν₀ (2*p) (d.rowEntry hk X hj ht x) D

def AllCellOrders (d : Board s w N θ M) (X : TangentV) (p : ℝ) (H : ℝ) : Prop :=
  ∀ {i} (hi : i < endIndex), ∀ {r : ℝ} (b : Seed.Cover r) (j : Fin b.n),
    BoundUpTo ν₀ (2*p) (fun z => Room.crudeCell b j (∫ t, d.stepDirection hi X z t)) H

def AllTailOrders (d : Board s w N θ M) (X : TangentV) (p : ℝ) (H γ c : ℝ) : Prop :=
  ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {j : ℕ} (hj : j ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc j), t ≤ -Critical.Budget.a*A →
    (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
    ∀ (x : PT) (u : ℝ), 16*A^2 ≤ u →
      (u*Real.exp t ≤ dist x.1 x.2 →
        BoundUpTo ν₀ (2*p) (d.rowEntry hk X hj ht x) (Real.exp (c*A-γ*u)*H)) ∧
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (Metric.closedBall x.1 (u*Real.exp t))).space] Y ∧
        BoundUpTo ν₀ (2*p) (fun z => d.rowEntry hk X hj ht x z - Y z)
          (Real.exp (c*A-γ*u)*H)

/-- A single choice of constants and local surrogate works for the entire
interval of real moment orders up to twice the prescribed order. -/
theorem T_crude_real (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    {p : ℝ} (hp : 0 < p) :
    ∃ γ > (0:ℝ), ∃ c : ℝ, 0 < c ∧ ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        d.AllPointOrders X p (Real.exp (c*A)*H) ∧ d.AllCellOrders X p (Real.exp (c*A)*H) ∧
        d.AllTailOrders X p H γ c := by
  obtain ⟨γ,hγ,c,hc,h⟩ := T_crude_all W φ m B family (Nat.ceil_pos.mpr hp)
  have hk : 2*p ≤ (↑(2*⌈p⌉₊):ℝ) := by
    push_cast;exact mul_le_mul_of_nonneg_left (Nat.le_ceil p) (by norm_num)
  refine ⟨γ,hγ,c,hc,fun M₀ => ?_⟩
  filter_upwards [h M₀] with N hn
  intro A θ M C J s w d hM g hw hv X H hf
  obtain ⟨hu,_,hb,_,ht⟩ := hn d hM g hw hv X hf
  refine ⟨?_,?_,?_⟩
  · intro k h₁ j hj t ha
    exact ⟨(hu h₁ hj ha).1.up_to hk,fun x => ((hu h₁ hj ha).2 x).up_to hk⟩
  · intro i hi r b u
    exact (hb hi b u).up_to hk
  intro k h₁ j hj t ha hy hi x u hu
  obtain ⟨hs,Y,hm,hl⟩ := ht h₁ hj ha hy hi x u hu
  exact ⟨fun hsep => (hs hsep _ le_rfl).up_to hk,Y,hm,(hl _ le_rfl).up_to hk⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
