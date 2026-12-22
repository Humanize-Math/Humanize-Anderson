import PaperAlignment.ShapeJumpMean
import PaperAlignment.ShapeJumpChoices
import PaperAlignment.ShapeDriftRelay
import Critical.SpatialRestartPrior

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpWitnessFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpWitnessSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpWitnessBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

variable {r : ℕ}
local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "load₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)

def shapeOldIntegral (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV)
    (x : UnitTorus) (z : ℕ → Ω) : ℝ :=
  (rad k ^ 8)⁻¹ * ∫ p in Shot.cube (rad k) (M*Real.log N) x,
    (d.driftOldPulse hk hi X z p - d.driftOldDifference hk hi X z p).re

theorem shapeEarlierFormula (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV)
    (x : UnitTorus) (z : ℕ → Ω) :
    d.shapeEarlierSlice hk hi X x z =
      (d.cubeProbe hk x (d.shapeOldMean hk X) - d.shapeOldIntegral hk hi X x z) / scaling w A (r₀) X := by
  change d.cubeProbe hk x (d.shapeOldMean hk X - Move.current d hk (hi.trans hk) X z) / _ = _
  rw [map_sub]
  suffices hh : d.cubeProbe hk x (Move.current d hk (hi.trans hk) X z) = d.shapeOldIntegral hk hi X x z by
    rw [hh]
  unfold shapeOldIntegral
  change (rad k ^ 8)⁻¹ * (∫ p in Shot.cube (rad k) (M*Real.log N) x,
    (Reading.report (d.site hk).positive (Move.current d hk (hi.trans hk) X z) p).re) = _
  simp_rw [d.driftOld_report hk hi X z]

local notation "ε₀" => Real.exp (-16*A)

/-- Before subtraction of the deterministic mean, estimate only the old
pulse and the difference with the previous contact.  The index may
be selected from the observed environment. -/
def shapeOldWitness (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ) (x : UnitTorus) (ρ a₁ a₂ : ℝ) :=
  ∃ (F : Pieces.Tape → ℝ) (Q : (ℕ → Ω) → ℝ),
    RawMajor W ρ 128 F (a₁/2) (a₂/2) (ε₀) ∧ Bound ν₀ 128 Q ((ε₀)/2) ∧
    ∀ᵐ z ∂ν₀, ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ‖d.shapeOldIntegral hk hi X x z‖ / scaling w A (r₀) X ≤ ‖F (Pieces.project W z)‖ + ‖Q z‖

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem shift_cost {F : Pieces.Tape → ℝ} (h : RawMajor W ρ 128 F (a₁/2) (a₂/2) r₁)
    (hc : 0 ≤ c) (h₁ : c ≤ a₁/2) (h₂ : c ≤ a₂/2) :
    RawMajor W ρ 128 (fun ω => ‖F ω‖ + c) a₁ a₂ r₁ := by
  have he := (Real.norm_of_nonneg hc).le
  have hf : RawMajor W ρ 128 (fun _ => c) (a₁/2) (a₂/2) 0 :=
    RawMajor.single (G:=fun _ => c) (x:=0) measurable_const measurable_const
      (fun _ _ _ => rfl) (Bound.constant (he.trans h₁)) (Bound.constant (he.trans h₂))
      (Bound.constant (by simp))
  simpa only [max_self,two_mul,add_halves,add_zero] using h.norm.add (by decide) hf

theorem shapeOldSelected {hk : k ≤ endIndex} {x : UnitTorus}
    (h : d.shapeOldWitness hk X lo x ρ a₁ a₂)
    (h₁ : ‖d.cubeProbe hk x (d.shapeOldMean hk X)‖ / (σ₀) ≤ a₁/2)
    (h₂ : ‖d.cubeProbe hk x (d.shapeOldMean hk X)‖ / (σ₀) ≤ a₂/2) :
    d.shapeSelected hk X lo x ρ a₁ a₂ := by
  obtain ⟨F,Q,hF,hQ,hh⟩ := h
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hs : 0 < (σ₀) := hσ
  have hc := div_nonneg (norm_nonneg (d.cubeProbe hk x (d.shapeOldMean hk X))) hs.le
  refine ⟨_,Q,shift_cost hF hc h₁ h₂,hQ,?_⟩
  filter_upwards [hh] with z hz
  obtain ⟨i,hl,hi,hb⟩ := hz
  refine ⟨i,hl,hi,?_⟩
  rw [d.shapeEarlierFormula, norm_div,Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hc)]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) hs.le).trans ?_
  rw [add_div,add_comm,add_right_comm _ _ ‖Q z‖]
  exact add_le_add hb le_rfl

def shapeOldWindows (j l lo : ℕ) (u a₁ : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x : UnitTorus,
    d.shapeOldWitness hk.le X lo x (sensorRadius (F₀.pinned rₛ) l) a₁ (Real.exp ((u-15)*A))

theorem shapeOldSelectedHistory (h : d.shapeOldWindows j l (j-r) u (A^(r+13)*H/(σ₀)) X)
    (hr : d.ShapeRetention) (hs : d.SafeCost) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hc : (σ₀) ≤ Real.exp (13*A)*H)
    (hd : ∀ i, j-r ≤ i → i ≤ j → (load₀).D i X ≤ A^r * H)
    (hu : historyExponent m+74 ≤ u)
    (hC : rowCost β M N ≤ Real.exp (5*A))
    (hT : (2*(|M*Real.log N|+1))^4 ≤ A^12) :
    d.shapeSelectedHistory j l (j-r) u (A^(r+13)*H/(σ₀)) X := by
  intro k hk hk' hke x
  have hw := h k hk hk' hke x
  have hlo : j-r ≤ k := by
    obtain ⟨_,_,_,_,hz⟩ := hw
    obtain ⟨_,_,ha,hb,_⟩ := hz.exists
    exact ha.trans hb
  refine d.shapeOldSelected hw
    (d.shapeOldMeanProbe hke.le X hr hs hh hv hc (hd k hlo hk') hT x)
    ((d.shapeOldMeanHigh hke.le X hr hC x).trans ?_)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have he : 2 ≤ Real.exp A := by linarith only [(F₀.pinned rₛ).large,Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hu (F₀.pinned rₛ).pos.le]


end Board
end Gauge
end Critical.Shield.Method.Vary
end
