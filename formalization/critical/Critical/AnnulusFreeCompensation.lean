import Critical.AnnulusFreeCovariance
import Critical.AnnulusAccept
import Critical.AnnulusTransport
import Critical.AnnulusHeatEvent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlPaymentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularWhirlPaymentSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlPaymentBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical



open FreeSum LinearFlow TwoLoop.Physical

attribute [local instance] Room.dual

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem _root_.Critical.Tangent.Radii.Fit.price_bottom
    {N A θ : ℝ} (p : Fit N A θ) (hn : Real.exp 100 ≤ N) {j : ℕ}
    (hj : j ≤ Tangent.Radii.count N A θ) :
    -A ≤ Real.log (Tangent.Radii.radius N A θ j) := by
  have ht := p.time_zero
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) p.width.le
  have hu := (Real.le_log_iff_exp_le (zero_lt_one.trans p.positive)).mpr hn
  have hx : 1 + -A ≤ Tangent.Radii.phase N A θ j := by
    simp only [Tangent.Radii.phase,Nat.cast_zero,sub_zero] at ht ⊢
    linarith only [hm,ht,hu]
  rw [Real.le_log_iff_exp_le (p.pos hj)]
  refine le_trans ?_ (p.brackets hj).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1] :
    2 ≤ Real.exp 1) (Real.exp_pos _).le).trans (by rw [←Real.exp_add];exact Real.exp_le_exp.mpr hx)

def centeredCurrent (hj : j ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  d.centeredForward hj X z - (s.scheduled d.fit d.small hj).modeFunctional (h₀) 0 z
    (d.U hj X (level s N θ j) z)

def RowBudget :=
  ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*‖(h₀).combined (coord (endLevel+1)) l‖ ≤
    (β/2)^2 * Shot.speed m A

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem row_budget (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ C J} {s : Gauge W φ m B A} {w : Input}
      (b : Board s w N θ C), w ∈ Plate β J A →
      b.RowBudget ∧ Shot.transportStart β ≤ A ∧ Real.exp 100 ≤ N := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (Room.coord_small (W:=W) (B:=B) φ m)
  filter_upwards [small_cutoff W φ m B,eventually_ge_atTop (Shot.transportStart β),
    eventually_ge_atTop L,eventually_ge_atTop (Real.exp 100)] with N he ht hl hn
  intro A θ C J s w b hp
  exact ⟨hL A (hl.trans b.fit.low) b.room.self_of_nhds (he b hp) _,ht.trans b.fit.low,hn⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem centered_cancellation {μ : Measure (ℕ → Ω)} {V Q : (ℕ → Ω) → ℝ}
    (h₁ : Integrable Q μ ∧ ∫ z, Q z ∂μ = 0)
    (h₂ : Integrable (fun z => (V z - ∫ u, V u ∂μ) * Q z) μ ∧
      (∫ z, (V z - ∫ u, V u ∂μ) * Q z ∂μ) = 0) (c : ℝ) :
    Integrable (fun z => c * Q z * -V z) μ ∧ (∫ z, c * Q z * -V z ∂μ) = 0 := by
  let m₀ := ∫ u, V u ∂μ
  have e : (fun z => c * Q z * -V z) =
      fun z => -c * ((V z - m₀)*Q z + m₀*Q z) := by funext z;ring
  rw [e]
  refine ⟨(h₂.1.add (h₁.1.const_mul m₀)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add h₂.1 (h₁.1.const_mul m₀),
    integral_const_mul,h₁.2,h₂.2]
  ring

theorem centeredCurrent_integral (hj : j ≤ endIndex) (X : TangentV)
    (hb : d.RowBudget) (hT : Shot.transportStart β ≤ A) (hn : Real.exp 100 ≤ N) :
    Integrable (fun z => d.centeredCurrent hj X z * d.rowPotential hj z) ν₀ ∧
    -(load₀).b j X = 2*∫ z, d.centeredCurrent hj X z * d.rowPotential hj z ∂ν₀ := by
  let p := s.scheduled d.fit d.small hj
  let a := d.motion hj X
  have he : level s N θ j ≤ endLevel := s.grid.first_le ((d.radius_upper hj).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact (s.endShot d.fit d.small).arc.2))
  obtain ⟨e⟩ := a.swirls (d.fit.positive.le.trans d.fit.low)
  have hr : p.Transport (h₀) (a.response (level s N θ j)) :=
    ((e.earlier he).transports p hb).1
  obtain ⟨b,hk,hc⟩ := hr.thermal hT (d.fit.price_bottom hn hj)
  have h₁ := (hk 0 (Or.inl rfl)).cancel
  have h₂ := hc.cancel
  simp only [Shot.centeredProbe,ContinuousLinearMap.smul_apply,smul_eq_mul] at h₂
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have h₃ := centered_cancellation (V:=p.observedMode 0 w) h₁ h₂ c
  obtain ⟨h₄,h₅⟩ := d.centeredForward_integral hj X
  have hU (z : ℕ → Ω) :
      d.U hj X (level s N θ j) z = c • a.response (level s N θ j) z := rfl
  have h₆ : (fun z => d.centeredCurrent hj X z * d.rowPotential hj z) =
      fun z => d.centeredForward hj X z * d.rowPotential hj z -
        c * p.modeFunctional (h₀) 0 z (a.response (level s N θ j) z) *
          -(p.observedMode 0 w z) := by
    funext z
    rw [centeredCurrent,hU,map_smul,smul_eq_mul,sub_mul]
    rfl
  rw [h₆]
  refine ⟨h₄.sub h₃.1,?_⟩
  rw [integral_sub h₄ h₃.1,h₃.2,sub_zero,h₅]

end Board
end Gauge
end Critical.Shield.Method.Vary
