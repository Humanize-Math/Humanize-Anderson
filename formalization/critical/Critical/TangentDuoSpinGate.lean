import Critical.TangentDuoSpinMoved
import Critical.TangentDuoSpinScan
import Critical.TangentDuoSpinDiffer
import Critical.AnnulusFreeCellForm
import Critical.AnnulusFreeBeams
import Critical.AnnulusFreeApertureShift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinGateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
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

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance duoSpinGateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinGateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i


variable {x : UnitTorus} (π : Coupling W (shiftNoise x))

private theorem spin_rate_scale {E D Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Z → D →L[ℝ] E} (h : Integrable T μ) (a : ℝ) :
    Integrable (fun z => a • T z) μ :=
  Integrable.smul (β:=D →L[ℝ] E) (f:=T) a h

private theorem spin_rate_scale_bound {E D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} (T : D →L[ℝ] E)
    (ht : ‖T‖ ≤ R) (a : ℝ) : ‖a • T‖ ≤ ‖a‖*R :=
  (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

private theorem spin_signed_sandwich (R S T : Op) (h : S = T) (c : ℝ) :
    (c:ℂ) • (R*(S*R)) = -c • -(R*T*R) := by
  rw [h,neg_smul,smul_neg,neg_neg,mul_assoc]
  exact Complex.coe_smul _ _

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turnTest_regular (i : ℕ) :
    Integrable (b.turnTest i) (ν₀) ∧ ∃ c : ℝ, ∀ z, ‖b.turnTest i z‖ ≤ c := by
  let p := s.flat_shot b.grid i
  let a := b.front i
  letI : SecondCountableTopology ((D₁) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (D₁)).symm.isometry.isEmbedding.secondCountableTopology
  let V := h.jointInput (π₁) p.bound
  have hm := Shot.inverse_strong (model a) (p.potential_strong h)
  let T := Tangent.Region.compressed a.G V.rate
  have hs : StronglyMeasurable T :=
    noise_measured (R:=a.G) (L:=V.rate) V.measured_rate hm (model a).compact
  have he : b.turnTest i = fun z => -((a.base^2)⁻¹:ℝ) • T z := by
    funext z
    apply ContinuousLinearMap.ext
    intro u
    have hi : h.jointRate (π₁) ((level) i) z u = V.rate z u := by
      rw [Room.jointRate,dif_pos (show (level) i ≤ s.grid.k from p.bound)]
    change (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (h.jointRate (π₁) ((level) i) z u * a.G z)) =
      -((a.base^2)⁻¹:ℝ) • -(a.G z * V.rate z u * a.G z)
    exact spin_signed_sandwich (a.G z) _ _ hi _

  let R := (a.S/β)^2*((Room.motionBudget s:ℝ)*‖h.combined (π₁) ((level) i)‖)
  have hh : ∀ z, ‖T z‖ ≤ R := by
    exact fun z =>
      ((Shot.MotionData.sandwich (a.G z)).opNorm_comp_le (V.rate z)).trans (mul_le_mul
        ((Shot.MotionData.sandwich_bound _).trans
          (pow_le_pow_left₀ (norm_nonneg _) ((model a).upper z) 2))
        (V.rate_bound z) (norm_nonneg _) (sq_nonneg _))
  have ht : Integrable T (ν₀) :=
    Integrable.mono' (f:=T) (μ:=ν₀) (integrable_const R) hs.aestronglyMeasurable (.of_forall hh)
  rw [he]
  refine ⟨spin_rate_scale (D:=(D₁)) (E:=(Op)) (T:=T) ht (-((a.base^2)⁻¹:ℝ)), ‖-((a.base^2)⁻¹:ℝ)‖*R,fun z => ?_⟩
  exact spin_rate_scale_bound (D:=(D₁)) (E:=(Op)) (T z) (hh z) (-((a.base^2)⁻¹:ℝ))

def spinProbe (hi : i < endIndex) (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) : Op →L[ℝ] ℝ :=
  let a := 1 / ((b.grid.cells ⟨i,hi⟩):ℝ)
  let hn : 0 < (b.grid.cells ⟨i,hi⟩:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  (a/(r₁))^6 • (q₁).cellForm h (h.observation_time (q₁).bound (q₁).arc)
    (one_div_pos.mpr hn) (D₀*Real.log A) (tile t j)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_probe_apply (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (T : Op) :
    b.spinProbe hi t j T = (b.turnView hi hl hu).cellMean (D₀*Real.log A) t T j := by
  have he := b.spin_change_eq hi hl hu t j T
  change b.spinProbe hi t j T - b.spinForm i (tile t j) T = _ at he
  exact sub_left_inj.mp he

def spinRate (hj : j < endIndex) (t : UnitTorus) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) (z : ℕ → Ω) : D₁ →L[ℝ] ℝ :=
  (b.spinProbe hj t i).comp (b.turnTest j z)


private theorem rate_compose {E D Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Z → D →L[ℝ] E} (h : Integrable T μ) (a : E →L[ℝ] ℝ) :
    Integrable (fun z => a.comp (T z)) μ :=
  ContinuousLinearMap.integrable_comp (𝕜:=ℝ) (H:=D →L[ℝ] E) (E:=D →L[ℝ] ℝ)
    (φ:=T) (ContinuousLinearMap.compL ℝ D E ℝ a) h

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spinRate_integrable (hj : j < endIndex) (t : UnitTorus) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) :
    Integrable (b.spinRate hj t i) (ν₀) := by
  exact rate_compose (D:=(D₁)) (E:=(Op)) (T:=b.turnTest j)
    (b.turnTest_regular j).1 (b.spinProbe hj t i)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_rate_moves (hm : MovingProbes m) (hj : j < endIndex) {t : UnitTorus} {i k : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)}
    (hx : tile t k = tile t i + x) :
    ∀ᵐ z ∂π.law, ∀ u, b.spinRate hj t i z.1 u =
      b.spinRate hj t k z.2 (shiftBundle ((last)+1) x u) := by
  filter_upwards [b.arm_transfer π hm j] with z hz
  intro u
  let T := b.turnTest j z.1 u
  let U := b.turnTest j z.2 (shiftBundle ((last)+1) x u)
  let p := s.flat_shot b.grid j
  let a := 1 / (b.grid.cells ⟨j,hj⟩:ℝ)
  let F := p.cubeIntegral h a (D₀*Real.log A)
  change (a/b.grid.scale j)^6 * F T (tile t i) = (a/b.grid.scale j)^6 * F U (tile t k)
  rw [hx]
  apply congrArg ((a/b.grid.scale j)^6 * ·)
  exact (b.probe_move j _ _ (T:=T) (U:=U) (hz u) (tile t i)).symm

def spinScreen (hj : j < endIndex) (t : UnitTorus) (H₁ : Set (ℕ → Ω)) (R c : ℝ) :=
  Response.focused ν₀ (OffBall.regions W) H₁ t R c (b.spinRate hj t)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_screen_moves (hm : MovingProbes m) (hj : j < endIndex) {t : UnitTorus} {i k : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)}
    {H₁ : Set (ℕ → Ω)} (hh : ∀ᵐ z ∂ν₀, z ∈ H₁) (R c : ℝ)
    (hx : tile t k = tile t i + x) :
    ∀ᵐ z ∂π.law, ∀ u, b.spinScreen hj t H₁ R c i z.1 u =
      b.spinScreen hj t H₁ R c k z.2 (shiftBundle ((last)+1) x u) := by
  simp only [spinScreen,Response.focused,hx]
  exact π.aperture_shift hh (b.spinRate_integrable hj t i) (b.spinRate_integrable hj t k)
    (b.spin_rate_moves π hm hj hx)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_screen_meas (hj : j < endIndex) (t : UnitTorus) {H₁ : Set (ℕ → Ω)}
    (hm : MeasurableSet H₁) (R c : ℝ) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) :
    StronglyMeasurable (b.spinScreen hj t H₁ R c i) :=
  aperture_local hm (OffBall.rawInfo W _).le


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
