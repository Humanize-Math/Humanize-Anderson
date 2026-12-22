import Critical.SpatialRestartMacroImport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroDutyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 140000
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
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
local instance macroDutySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroDutyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_duty_room {o : ℕ} (hh : A^o ≤ Real.exp A)
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (ht' : -A/100 ≤ t) :
    A^o*s.grid.t 0 ≤ s.grid.t (l+1) := by
  have h₀ : Real.exp A * s.grid.t 0 ≤ Real.exp (-A) := by
    have hu := (Real.sqrt_le_iff.mp s.initial_radius).2
    refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
    rw [div_pow,sq (Real.exp (-A)),← mul_div_assoc,←mul_assoc,
      ←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    exact div_le_self (Real.exp_pos _).le (by norm_num)
  have he : Real.exp (-A) ≤ RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
    rw [RealAxis.HeatSymbol.time,neg_neg,←Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [s.pos,ht',ht.2]
  rw [s.grid.logPoint_time,min_eq_left (show l+1 ≤ s.grid.k from hl)] at he
  exact (mul_le_mul_of_nonneg_right hh (s.grid.pos _).le).trans (h₀.trans he)

theorem terminal_thin (q : Plan β) :
    ∀ᶠ A in atTop, ∀ {t : ℝ}, t ≤ -β*A →
      Alarm.Thermal.Slender t ∧ A^2*Real.exp t ≤ 1 := by
  filter_upwards [terminal_exp_poly 1 2 q.beta,terminal_exp_poly (2*Real.pi) 0 q.beta,
    eventually_ge_atTop (0:ℝ)] with A h₁ h₂ h₀ t ht
  rw [one_mul] at h₁
  rw [pow_zero,mul_one] at h₂
  have he {C : ℝ} (h : C ≤ Real.exp (β*A)) :
      C*Real.exp t ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
    rw [←Real.exp_add,Real.exp_le_one_iff]
    linarith only [ht]
  exact ⟨⟨Real.exp_le_one_iff.mpr (ht.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) h₀)),he h₂⟩,he h₁⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_duty {x : State}
    (hy : Through (s.sample x) P (-β*A) (2*R)) :
    s.BeforeShot (-A,x,0) (-β*A) (2*R) := by
  intro i hi y hz hy'
  refine (s.ratio_le (-A,x,0) i y _).mpr ?_
  have hh : Through (s.rolling (- -A) x) P (-β*A) (2*R) := by
    rw [neg_neg,s.rolling_at_base]
    exact hy
  exact hh i hi y hz hy'.le

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_probes (m : Method q.setup) {K : ℝ}
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A), RateProbes s K := by
  filter_upwards [Method.meshes hL q.setup] with A hm s
  intro i hi y k
  refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos (i+1))) ?_
    (show (0:ℝ) < 1 from zero_lt_one) y _) (hm s.grid i hi y k)
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
