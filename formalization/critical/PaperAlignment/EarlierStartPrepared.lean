import PaperAlignment.EarlierStartBound
import PaperAlignment.EarlierPreparation

/-! A uniform price and rate for every fixed initial power window and every positive integer moment. -/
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



theorem earlier_start_prepared (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (a : PulseInitial q) :
    ∃ r' : ℕ, ∀ n : ℕ, 0 < n → ∀ᶠ N in atTop, ∀ {A θ M J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      ∀ p : ℕ, ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ) (e : s.Shot y),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        Real.exp y ≤ (⌊A⌋₊:ℝ)^p * Tangent.Radii.radius N A θ 0 →
        ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ H →
        ∀ (v : PT) {u : ℝ}, 0 ≤ u → u*Real.exp y ≤ dist v.1 v.2 →
        Bound ((ν₀).restrict (d.room.self_of_nhds.safe (s.grid.firstFace y))) n
          (d.rowEntry (Nat.zero_le (Tangent.Radii.count N A θ)) X e.bound e.arc v)
          (earlierStartCost a A (p*2+4) ((p*2+4)*r')*earlierStartFactor a u*H) := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨r',hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  refine ⟨r',?_⟩
  intro n hn
  obtain ⟨T,ht⟩ := eventually_atTop.1 ((Method.meshes hp q.setup).and (Room.width_moment hn W φ m hB))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (200*Real.pi),
    eventually_ge_atTop (8*(2+1+B+1)*Real.exp 2)] with N hT hπ hA A θ M J s w d hlen hx
  obtain ⟨hm,hw⟩ := ht A (hT.trans d.fit.low)
  have hg : ‖w.2.1.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hp : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hy := hw d.room.self_of_nhds d.room ((half_le_self s.pos.le).trans_eq hlen.symm)
  intro p k hk y e hl hu hs X H hX v u h₀' hd
  obtain ⟨hj,hS,ht'⟩ := d.short_window hk (hA.trans d.fit.low) hl hu hs
  rw [←d.point_time e] at hS
  have hh := ((Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu).trans (d.radius_upper hk)
  have hsmall : Alarm.Thermal.Slender y := by
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [hh,s.pos]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos y),one_div,←Real.exp_neg]
    linarith only [hπ.trans d.fit.low,hh,Real.add_one_le_exp (-y)]
  exact d.earlier_start_bound e a hsmall hj hS v h₀' hd X hX hg hp (hr hj ht') hn hy

#print axioms earlier_start_prepared
end Board
end Gauge
end Critical.Shield.Method.Vary