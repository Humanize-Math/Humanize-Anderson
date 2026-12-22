import PaperAlignment.EarlierMicroscopic
import PaperAlignment.EarlierJumps

/-! The actual bare response and every intermediate insertion, on a common comparison ball. -/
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


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



variable {x : UnitTorus} {z z' : ℕ → Ω}
local notation "UV" => UnitTorusL2
local notation "Q₀" => C(UnitTorus,ℝ)
open Shot

def earlierC (q : Plan β) := (Room.compact_pulse q).choose
def earlierDecay (q : Plan β) := (Room.compact_pulse q).choose_spec.choose
local notation "obsR" => Real.exp y
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e

theorem earlier_columns (hs : Alarm.Thermal.Slender y) (z : ℕ → Ω) :
    0 < earlierC q ∧ 0 < earlierDecay q ∧ (obsA).S ≤ 1 ∧
    ∀ u, CompactInput ((obsA).G z (normalPulse (obsA) u)) u obsR (earlierC q/(obsA).S) (earlierDecay q) := by
  obtain ⟨hc,hd,h⟩ := (Room.compact_pulse q).choose_spec.choose_spec
  exact ⟨hc,hd,(d.point_time e).trans_le (pow_le_one₀ (Real.exp_pos _).le hs.1),
    h (h₀) e.bound e.arc hs (obsA).positive le_rfl z⟩

theorem earlier_v_test (hm : InitialMatch (h₀) x R z z')
    (hz : z ∈ (h₀).safe (obs)) (hz' : z' ∈ (h₀).safe (obs)) :
    EarlierOn x R ((obsA).b.V z'-(obsA).b.V z) (maskCharge (h₀) x R z z' (obs)) := by
  have hh := hm.potential ((h₀).safe_good hz).1 ((h₀).safe_good hz').1 (obs)
  rw [(h₀).potential,(h₀).potential] at hh
  exact hh


theorem compare_initial {p : PT} (hs : Alarm.Thermal.Slender y)
    (hR : 0 ≤ R) (hx : dist x p.1 ≤ R/240) (hy : dist x p.2 ≤ R/240)
    (hm : InitialMatch (h₀) x R z z') (hz : z ∈ (h₀).safe (obs))
    (hz' : z' ∈ (h₀).safe (obs)) (V : Input) :
    let T := d.firstVariation y V z
    let U := d.firstVariation y V z'
    ‖Reading.report (obsA).positive (sandwich (obsA) z' V.2.1 U) p -
      Reading.report (obsA).positive (sandwich (obsA) z V.2.1 T) p‖ ≤
      earlierBill (earlierC q) β (obsA).S (earlierLegFee (obsA) z' V.2.1 U)
        (earlierGain obsR R (earlierDecay q) ((obsA).b.V z'-(obsA).b.V z) (maskCharge (h₀) x R z z' (obs))) (earlierGain obsR R (earlierDecay q) (U-T) (d.firstCharge x R y z z' V)) := by
  intro T U
  obtain ⟨_,hδ,hu,hf⟩ := d.earlier_columns e hs z
  exact earlier_sandwich _ (Real.exp_pos _) hR hx hy hu hδ.le innerCharge_nonneg
    innerCharge_nonneg (d.earlier_v_test e hm hz hz') (d.first_test hm V y) hf

variable [StandardBorelSpace Ω] [Nonempty Ω]
def changeCharge (hi : i ≤ endIndex) (X : TangentV) (x : UnitTorus) (R y : ℝ) (z z' : ℕ → Ω) :=
  innerCharge s x R (Finset.Ico (ind i) (s.grid.firstFace y)) (d.inserted hi X z) (d.inserted hi X z')

theorem compare_changes {p : PT} (hs : Alarm.Thermal.Slender y)
    (hR : 0 ≤ R) (hx : dist x p.1 ≤ R/240) (hy : dist x p.2 ≤ R/240)
    (hm : InitialMatch (h₀) x R z z') (hz : z ∈ (h₀).safe (obs))
    (hz' : z' ∈ (h₀).safe (obs)) (hi : i ≤ endIndex) (X : TangentV) :
    let c := -(scaling w A (r₀) X)
    let T := c • d.changeSum y hi X z
    let U := c • d.changeSum y hi X z'
    ‖Reading.jump (obsA) z' U p - Reading.jump (obsA) z T p‖ ≤
      earlierBill (earlierC q) β (obsA).S ((obsA).S*‖U‖/β)
        (earlierGain obsR R (earlierDecay q) ((obsA).b.V z'-(obsA).b.V z) (maskCharge (h₀) x R z z' (obs))) (earlierGain obsR R (earlierDecay q) (U-T) (‖c‖*d.changeCharge hi X x R y z z')) := by
  intro c T U
  obtain ⟨_,hδ,hu,hf⟩ := d.earlier_columns e hs z
  refine earlier_jump (a:=d.point e) (U:=U) (T:=T) (z:=z) (z':=z') (K:=‖c‖*d.changeCharge hi X x R y z z')
    (L:=maskCharge (h₀) x R z z' (obs)) (Real.exp_pos y) hR hx hy hu hδ.le
    (by unfold maskCharge; exact innerCharge_nonneg)
    (mul_nonneg (norm_nonneg c) (by unfold changeCharge; exact innerCharge_nonneg)) (d.earlier_v_test e hm hz hz') ?_ hf
  unfold U T
  rw [←smul_sub]
  unfold changeSum changeCharge
  exact EarlierOn.scale innerCharge_test c

end Board
end Gauge
end Critical.Shield.Method.Vary