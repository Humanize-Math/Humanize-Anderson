import PaperAlignment.EarlierTable
import PaperAlignment.EarlierArc

/-! The table is bought before choosing either sample or either
endpoint. Its size depends only on the cluster bound. -/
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



variable {Z K₂ y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus

theorem point_table (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ θ Z : ℝ)
    (n : ℕ) (hZ : 30 ≤ Z) :
    ∃ g : LegRule q, ∀ᶠ N in atTop, ∀ {A C y : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → d.ThermalReserve 256 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ X : TangentV, ∃ e : s.Shot y, Nonempty (d.PointTable hk e X Z n g K₂) := by
  obtain ⟨g,hg⟩ := point_bound_rate W φ m B M (K₂+1) (largePower θ (chosenPower Z) (2*n)*2)
  refine ⟨g,?_⟩
  filter_upwards [hg,eventually_ge_atTop (10:ℝ),
    eventually_ge_atTop ((2*(2*n)+1:ℕ):ℝ)] with N h hA hv A C y s w d k hk hr hres hl hu hs X
  have ha := hA.trans d.fit.low
  obtain ⟨e,hl',_⟩ := d.shot_between hk hl hu
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  have hi (a : I) : i a ≤ k := candidate_le _
  have ht (a : I) := candidate_range d.fit hr hk ha hl hu hs a
  have hq (a : I) := d.point_ratios ((hi a).trans hk.le) e ha hZ (ht a).1 (ht a).2.1
  have hh (a : I) := h d hk ((hi a).trans k.le_succ) X e hu
    ((d.level_le hk.le (hi a) hr).trans hl') hres (hq a).1 (hq a).2
  choose H Y hY he using fun a => (hh a).2
  obtain ⟨T,hT,hb⟩ := pack_errors (hv.trans d.fit.low) hY
  refine ⟨e,⟨⟨H,T,hT,fun a => (hh a).1,?_⟩⟩⟩
  filter_upwards [ae_all_iff.mpr he] with z hz a i hi' r C' hn x p hp hp' ht'
  exact (hz a hn x p hp hp' ht').trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hb z a)) (Shot.factor_pos A _ w.2.1.2.1 X).le)

#print axioms point_table

end Board
end Gauge
end Critical.Shield.Method.Vary