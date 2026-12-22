import Critical.AnnulusFrozenFill
import Critical.SpatialWindowPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowPulseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)


theorem flexible_pulse (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {χ : ℝ} (hχ : 0 < χ) (a n : ℕ) (hf : 1 ≤ f) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M) {j l : ℕ} (hj : j < Tangent.Radii.count N A θ)
    {η b ε D κ K C H u c : ℝ} {o : ℕ} {X : TangentV} {E : Set (ℕ → Ω)},
    l ∈ between s N θ j → d.FrozenHigh X 256 H c →
    A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (l+1) → 0 ≤ ε → 0 ≤ b → c+26 ≤ η →
    FrozenWindow s (f+2+2*(4*n)) n b K η C ε D κ o →
    MeasurableSet E → (ν₀).real E ≤ Real.exp (-256*((c+11)*A)) →
    (∀ z : ℕ → Ω, z ∉ E → Cloud.CompactPast s.grid (fun r => d.room.self_of_nhds.frozenMask r z)
      (level s N θ (j+1)) n (f+2+2*(4*n)) A) →
    d.room.self_of_nhds.FrozenCells (level s N θ (j+1)) χ (256*((u+1)+2)) →
    d.FrozenRows hj X l f n (a+Even.offsetDegree χ A) u H E → d.FrozenPrice hj X l H c := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (flexible_prices W φ m B hχ a n hf)
  filter_upwards [eventually_ge_atTop L,buffer_inside (W:=W) (B:=B) m φ hχ] with N hN hi
  intro A θ M s w d j l hj η b ε D κ K C H u c o X E hl hco ht hε hb hη hz hs hp hc hd hr
  let r := Tangent.Radii.radius N A θ 0
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hco.1) (Real.exp_pos _)
  have hc' : scaling w A r X*‖kinetic (passing w A r X).2.1‖ ≤ Real.exp (c*A)*H := by
    rw [slope_matrix]
    let V := forward r w.2.1.2.1 X
    exact (norm_snd_le V.2.1.2).trans
      ((norm_snd_le V.2.1).trans ((norm_fst_le V.2).trans ((norm_snd_le V).trans hco.1)))
  have hk := (s.scheduled d.fit d.small hj).bound
  have hl' := (Finset.mem_Ico.mp hl).2
  have hT := d.frozen_tickets hj hl' hr (fun i =>
    d.frozen_higher_coarse ((pause_le s N θ (j+1) i).trans hj) (hl'.le.trans hk) hco Measure.restrict_le_self)
  exact ⟨E,hs,hp,hL A (hN.trans d.fit.low) d.room.self_of_nhds hl' hk Measure.restrict_le_self
    (Shot.factor_pos A r w.2.1.2.1 X) hH hc' ht hε hb hη hz hs (.of_forall hc) hd
    (hi d hj hl) hT⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
