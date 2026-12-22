import PaperAlignment.EarlierStartPrepared
import PaperAlignment.EarlierJointWindow

/-! Full physical separation on both sides of any scheduled change in the initial power window. -/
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




open Shot Rings
local notation "r" => Real.exp y
local notation "j₀" => s.grid.firstFace y
local notation "H₀" => UnitTorusL2
local notation "a₀" => d.point e
variable {u H : ℝ} {a : PulseInitial q}



variable {X : TangentV} {κ η K₀ : ℝ}

theorem earlier_start_major (hk : k < endIndex)
    (hl : rad k ≤ r) (hs : r ≤ (⌊A⌋₊:ℝ)^f * (r₀))
    (hH : 0 ≤ H) (X : TangentV) :
    H ≤ A^f*d.paperMajor X H k := by
  have ha := d.fit.positive.le.trans d.fit.low
  have hh := d.fit.pos (Nat.zero_le (endIndex))
  have hr : r / (r₀) ≤ A^f := (div_le_iff₀ hh).mpr
    (hs.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.floor_le s.pos.le) _) hh.le))
  have hc : H ≤ d.paperHeight X H :=
    (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (d.charge_nn (Nat.zero_le _) X))).trans (d.paperHeight_le _ X H)
  have he := d.earlier_major_scale (X:=X) (Nat.zero_le _) hk.le hH (one_le_pow₀ ha) hl hr
  rw [paperMajor,div_self hh.ne',Real.one_rpow,one_mul] at he
  exact hc.trans he

theorem earlier_start_adjust (a : PulseInitial q) (ha : 0 < A) (u : ℝ) (i j : ℕ) :
    0 ≤ earlierStartCost a A i j * earlierStartFactor a u := by
  have hc := Reading.report_bound.choose_spec.1
  have hb := q.beta
  have hp := q.setup.bound
  unfold earlierStartCost earlierStartPrice bareCost earlierStartFactor
  positivity

def EarlierStartRows (a : PulseInitial q) (k f g : ℕ) (κ η K₀ : ℝ) :=
  ∀ (l : ℕ), l ≤ k+1 → ∀ (hl : l ≤ endIndex)
    (X : TangentV) {H : ℝ}, ‖forward (r₀) w.2.1.2.1 X‖ ≤ H →
    ∀ (p : PT) {u : ℝ}, 0 ≤ u → u*r ≤ dist p.1 p.2 →
    let S := (h₀).safe (j₀)
    let L := d.motionAmount X H κ η (↑(2*f:ℕ)) K₀ u k
    let P₀ := earlierStartCost a A (f*2+4) ((f*2+4)*g)*earlierStartFactor a u*
      (A^f*d.paperMajor X H k)
    Bound ((ν₀).restrict S) 128 (d.rowEntry hl X e.bound e.arc p) (L+P₀)

theorem earlier_start_rows (a : PulseInitial q) (hk : k < endIndex)
    (hl : rad k ≤ r) (hs : r ≤ (⌊A⌋₊:ℝ)^f * (r₀))
    (h : d.NearWindow e k f κ η K₀) (g : ℕ)
    (hb : ∀ (X : TangentV) {H : ℝ}, ‖forward (r₀) w.2.1.2.1 X‖ ≤ H →
      ∀ (v : PT) {u : ℝ}, 0 ≤ u → u*r ≤ dist v.1 v.2 →
      Bound ((ν₀).restrict ((h₀).safe (j₀))) 128
        (d.rowEntry (Nat.zero_le (endIndex)) X e.bound e.arc v)
        (earlierStartCost a A (f*2+4) ((f*2+4)*g)*earlierStartFactor a u*H)) :
    d.EarlierStartRows e a k f g κ η K₀ := by
  intro l hl' hl₀ X H hX p u hu hd S L P₀
  have hm := (h X hX 0 (Nat.zero_le _) hs l (Finset.mem_Icc.mpr
    ⟨Nat.zero_le l,hl'⟩) p u hu).1 hd
  have hx := (hb X hX p hu hd).mono (mul_le_mul_of_nonneg_left
    (d.earlier_start_major hk hl hs ((norm_nonneg _).trans hX) X)
    (earlier_start_adjust a s.pos _ _ _))
  refine (hm.add hx (by decide)).major (d.rowEntry_measured hl₀ X e.bound e.arc p) ?_
  filter_upwards [ae_restrict_of_ae (d.annularEntry_eq e (Nat.zero_le _) hl₀ X p)] with z hz
  rw [hz,sub_add_cancel]

end Board
end Gauge
end Critical.Shield.Method.Vary