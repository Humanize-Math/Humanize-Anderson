import Critical.SpatialRestartOrbitTerminalAverage
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance orbitTerminalWideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel

local instance orbitTerminalWideSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitTerminalWideBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}

namespace Scan

variable [StandardBorelSpace Ω] [Nonempty Ω]
  (b : Scan Ω Γ I A) (a : Fin n → Channel)


theorem at_offset (d : Stencil Γ I n A) {k : ℕ} (hk : k ≠ 0) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ i t, Even.Bound ν₀ (2*k) (b.G i t) M)
    (F : Finset (I × I)) (hf : F ⊆ d.active) (t : Γ) :
    Even.Bound ν₀ (2*k) (fun z => ∑ p ∈ F, ((b.readings W a).motion W d).term t p z)
      (annularGain A k*M) := by
  let v := b.readings W a
  let V := v.motion W d
  let D := Real.exp (4*A) * ((M+M)+Even.pairCost k*(M+M))
  have hd : 0 ≤ D := by
    have hh := Even.pairCost_one k
    unfold D
    positivity
  have hp := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hk
  have he (p : I × I) (h : p ∈ d.active) : Even.Bound ν₀ (2*k) (V.term t p) D := by
    obtain ⟨r,hr,hi,_⟩ := v.single W d t p h
    let c := -d.weight p.1 p.2/d.denom p.1
    have hc : ‖c‖ ≤ Real.exp (4*A) := by
      rw [Real.norm_eq_abs,show c = -(d.weight p.1 p.2/d.denom p.1) from neg_div _ _,abs_neg]
      exact d.coeff p h
    have hu := b.conditional_even W a d p.1 t hp (hb _ _)
    have hh := Even.pair hk r hr hi hu (d.unit t p h) c
    have hnn : 0 ≤ Even.pairCost k := zero_le_one.trans (Even.pairCost_one k)
    exact hh.mono (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (Even.Bound.uniform_sum hp (T:=V.term t) F (fun p h => he p (hf h))).mono ?_
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hf)).trans d.count) hd).trans_eq ?_
  unfold D annularGain
  ring

end Scan
end Raw
end Critical.Tangent.Cylindrical
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalWideGaugeTerminalResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Even
theorem turnStep_256 (i : ℕ) (X : Column) (t : UnitTorus) {H : ℝ}
    (ha : annularGain A 128 ≤ Real.exp (13*A))
    (hf : |Shot.factor A (r₀) w.2.1.2.1 X| ≤ H) :
    Bound (ν₀) 256 (fun z => b.turnStep i X t z) (Real.exp (36*A)*H) := by
  let V := b.terminalMotion (i+1) X
  let Y := FlatTape.sampleRows b.grid (b.terminalWalk X (i+1))
  have hb := Y.at_offset W (h.channels (last))
      (V.pairs.stencil (last)) (by decide:(128:ℕ)≠0) (Real.exp_pos _).le (by
        intro i t
        have hY : Measurable (Y.G i t) := (Y.measured i).comp
          (measurable_const.prodMk measurable_id)
        refine (Bound.constant (x:=Real.exp (10*A)) (Real.norm_of_nonneg
          (Real.exp_pos _).le).le).major hY.aestronglyMeasurable ?_
        exact .of_forall fun z => by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Y.bound i t z)
      (b.batch (i+1) i) (Finset.filter_subset _ _) t
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  refine (hb.scale c).mono ?_
  rw [Real.norm_eq_abs,mul_comm]
  have hw : annularGain A 128 * Real.exp (10*A) ≤ Real.exp (36*A) := by
    refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [s.pos])
  exact mul_le_mul hw hf (abs_nonneg _) (Real.exp_pos _).le

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
