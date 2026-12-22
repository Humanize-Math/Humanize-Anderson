import PaperAlignment.EarlierPulse
import PaperAlignment.EarlierEvent

/-! The restart identity at every real observation radius. The
boundary term includes the velocity of the kinetic matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

def point : Contact (ℕ → Ω) β := (h₀).contact e.bound e.arc

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem point_time : (d.point e).S = (Real.exp y)^2 := by
  change RealAxis.HeatSymbol.time (-y) = _
  rw [RealAxis.HeatSymbol.time,neg_neg]

def pointForce (y : ℝ) (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  (h₀).tangentJet (s.grid.firstFace y) z ((forward (r₀) w.2.1.2.1) X) -
    d.U hi X (s.grid.firstFace y) z

def pointRow (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  e.blockRow (h₀) (r₀) X (d.U hi X (s.grid.firstFace y)) z

theorem point_eq (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :
    d.pointRow e hi X z = Shot.sandwich (d.point e) z ((forward (r₀) w.2.1.2.1) X).2.1
      (d.pointForce y hi X z) := by
  unfold pointRow pointForce
  let V := (h₀).tangentJet (s.grid.firstFace y) z ((forward (r₀) w.2.1.2.1) X)
  let U := d.U hi X (s.grid.firstFace y) z
  let a := d.point e
  change Shot.sandwich a z ((forward (r₀) w.2.1.2.1) X).2.1 V +
      (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (U * a.G z)) =
    Shot.sandwich a z ((forward (r₀) w.2.1.2.1) X).2.1 (V-U)
  rw [Shot.sandwich,Shot.sandwich,sub_mul,←add_sub_assoc,mul_sub,smul_sub,
    Complex.ofReal_neg,neg_smul,neg_smul,sub_neg_eq_add]

def pointOld (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :=
  let a := d.point e
  let b := d.site hi
  let input (x : UnitTorus) := Shot.returned a b z (Reading.pulse a x)
  ((a.S^3 / a.base^2:ℝ):ℂ) * (((b.base^2:ℝ):ℂ) *
    ⟪input p.1,d.current hi hi X z (input p.2)⟫_ℂ)

def pointChange (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :=
  Reading.jump (d.point e) z (d.pointForce y hi X z - d.force hi hi X z) p

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem point_core (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω)
    (hp : a.b.ref.D = b.b.ref.D) (v : State) (V U P T : Op) (p : PT)
    (hP : P = Shot.sandwich a z v V) (hT : T = Shot.sandwich b z v U) :
    Reading.report a.positive P p =
      ((a.S^3 / a.base^2:ℝ):ℂ) * (((b.base^2:ℝ):ℂ) *
        ⟪Shot.returned a b z (Reading.pulse a p.1),
          T (Shot.returned a b z (Reading.pulse a p.2))⟫_ℂ) -
        Reading.jump a z (V-U) p := by
  rw [hP,hT,Reading.report_pulse,Reading.jump,←mul_sub,
    ← Shot.restart a b z hp v V U,←mul_assoc,
    ←Complex.ofReal_mul,div_mul_cancel₀ _ (sq_pos_of_pos a.base_pos).ne']


theorem point_report (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :
    Reading.report (d.point e).positive (d.pointRow e hi X z) p =
      d.pointOld e hi X z p - d.pointChange e hi X z p := by
  have hp := (d.point e).principal.trans (d.site hi).principal.symm
  exact point_core (d.point e) (d.site hi) z hp _ _ _ _ _ p
    (d.point_eq e hi X z) (d.current_eq hi hi X z)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem normal_return_point (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) :
    Shot.returned a b z (Shot.normalPulse a x) = ((a.base⁻¹:ℝ):ℂ) •
      Shot.returned a b z (Reading.pulse a x) := by
  unfold Shot.returned Shot.normalPulse Reading.pulse
  rw [map_smul,map_smul,smul_sub]

theorem point_norm (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :
    let a := d.point e
    let b := d.site hi
    let input (x : UnitTorus) := Shot.returned a b z (Shot.normalPulse a x)
    ‖d.pointOld e hi X z p‖ =
      a.S^3*b.base^2*‖⟪input p.1,d.current hi hi X z (input p.2)⟫_ℂ‖ := by
  let a := d.point e
  let b := d.site hi
  have ha := a.positive
  have hb := a.base_pos
  dsimp only [pointOld]
  rw [normal_return_point,normal_return_point,map_smul,inner_smul_left,inner_smul_right,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_mul,norm_mul,
    Complex.conj_ofReal,Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ (d.point e).S^3 / (d.point e).base^2 by exact div_nonneg (pow_nonneg ha.le _) (sq_nonneg _)),
    Real.norm_of_nonneg (show 0 ≤ (d.point e).base⁻¹ from inv_nonneg.mpr hb.le)]
  rw [div_eq_mul_inv,←inv_pow]
  ring


end Board
end Gauge
end Critical.Shield.Method.Vary