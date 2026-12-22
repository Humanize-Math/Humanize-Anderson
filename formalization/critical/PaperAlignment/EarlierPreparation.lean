import PaperAlignment.EarlierBare
import PaperAlignment.EarlierSamples

/-! Uniform polynomial control for every radius in an arbitrary fixed initial power window. -/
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


private theorem early_norm (h : Trajectory.Body.Safe β J A w.2.1) (ha : 64 ≤ A) : ‖w.2.1.2.1‖ ≤ 1 := by
  have hp : 0 < A := by linarith only [ha]
  have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans h.strength.1)
    (Real.sqrt_pos.mpr hp)
  have he : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) hp.le).mpr (by norm_num; exact ha)
  rw [Real.norm_of_nonneg hg]
  have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 := h.strength.2.trans (by linarith only [Real.pi_le_four])
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans he) (Real.sqrt_pos.mpr hp)


theorem initial_prepared (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles) :
    ∃ r : ℕ, ∀ a : ℕ, 0 < a → ∀ᶠ A in atTop, ∀ {N θ M J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      ‖w.2.1.2.1‖ ≤ 1 ∧ ∀ p : ℕ,
      ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ a Y (bareCost q A (p*2+4) ((p*2+4)*r)) ∧
        ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ) (e : s.Shot y),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        Real.exp y ≤ (⌊A⌋₊:ℝ)^p * Tangent.Radii.radius N A θ 0 →
        ∀ {D : Set (ℕ → Ω)} {n : ℕ},
          (∀ z ∉ D, Cloud.RecentCells s.grid (fun r => d.room.self_of_nhds.mask r z)
            s.grid.k n (p*2+4)) →
          d.BareObservation e D n Y := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  refine ⟨r,?_⟩
  intro a ha
  filter_upwards [Method.meshes hp q.setup,Room.width_moment ha W φ m hB,
    eventually_ge_atTop (8*(2+1+B+1)*Real.exp 2)] with A hm hw hA N θ M J s w d hlen hx
  have hg := early_norm hx (by linarith only [s.large])
  have hp : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hy := hw d.room.self_of_nhds d.room ((half_le_self s.pos.le).trans_eq hlen.symm)
  refine ⟨hg,?_⟩
  intro p
  refine ⟨_,d.start_moment ha hy (p*2+4) ((p*2+4)*r),?_⟩
  intro k hk y e hl hu hs D n hc
  obtain ⟨hj,hS,ht⟩ := d.short_window hk hA hl hu hs
  have h₁ : (d.point e).S ≤ 1 := by
    have hlog := (Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu
    exact under (hlog.trans ((d.radius_upper hk).trans (by linarith only [s.pos])))
  rw [←d.point_time e] at hS
  exact d.bare_observation e hg hp h₁ hS (hr hj ht) hc hj ht

end Board
end Gauge
end Critical.Shield.Method.Vary