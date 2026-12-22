import PaperAlignment.EarlierJoin
import PaperAlignment.EarlierSamples

/-! Earlier boundaries at every real radius on the physical record. The exceptional set is chosen once for all block indices and all observation radii. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2600000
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



variable {Z K₂ y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus


private theorem size_of_safe (h : Trajectory.Body.Safe β J A w.2.1) (ha : 64 ≤ A) : ‖w.2.1.2.1‖ ≤ 1 := by
  have hp : 0 < A := by linarith only [ha]
  have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans h.strength.1)
    (Real.sqrt_pos.mpr hp)
  have he : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) hp.le).mpr (by norm_num; exact ha)
  rw [Real.norm_of_nonneg hg]
  have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 := h.strength.2.trans (by linarith only [Real.pi_le_four])
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans he) (Real.sqrt_pos.mpr hp)

theorem earlier_points (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ R J : ℝ, ∃ n : ℕ, ∀ M K₂ θ Z : ℝ, 30 ≤ Z →
      ∃ g : LegRule q, ∀ᶠ N in atTop, ∀ {A C : ℝ} {s : Gauge W φ m B A} {w : Input}
        (d : Board s w N θ M), Regime C N θ → -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
        withinCap (s.sample w.2.1) P (R*(s.sample w.2.1).i.variance) (s.sample w.2.1).r.k →
        ∃ D : Set (ℕ → Ω), MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
        ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
        ∀ X : TangentV, ∃ e : s.Shot y, ∃ t : d.PointTable hk e X Z n g K₂, PhysicalPoint D t := by
  filter_upwards [sample_history W φ hβ hH] with B he
  intro q m hm hh hδ R J
  obtain ⟨n,hc⟩ := he q m hm hh hδ R J
  refine ⟨n,?_⟩
  intro M K₂ θ Z hZ
  obtain ⟨g,hg⟩ := point_selection W φ m B M K₂ θ Z n hZ
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hc (historyDepth θ (chosenPower Z) (2*n)))
  refine ⟨g,?_⟩
  filter_upwards [hg,eventually_ge_atTop T,point_changes W φ m B,
    reserve_even (by decide : 0 < 128) W φ m B hh] with N h₁ ht h₂ h₃ A C s w d hr hw hx hcap
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  have hres : d.ThermalReserve 256 :=
    h₃ d hw' (size_of_safe hx (by linarith only [s.large]))
  obtain ⟨D,hD,hp,hq⟩ := hT A (ht.trans d.fit.low) d.room.self_of_nhds hw hx hcap
  refine ⟨D,hD,hp,?_⟩
  intro k hk y hl hu hs X
  obtain ⟨e,t,he⟩ := h₁ d hk hr hres hl hu hs X
  exact ⟨e,t,physical_point t hr hl hu hq he (h₂ d hk hr hw' hl hu e X)⟩


end Board
end Gauge
end Critical.Shield.Method.Vary