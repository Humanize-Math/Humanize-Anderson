import Critical.TangentThermalPreold
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalPoolFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem covered_slots {f : (ℕ → Ω) → ℂ} {E : Set (ℕ → Ω)} {r : ℕ}
    (S : Fin (r+1) → Set (ℕ → Ω)) (hs : ∀ i, MeasurableSet (S i))
    (hf : ∀ i, Capped ((ν₀).restrict (S i)) 16 f H)
    (hu : ∀ z ∉ E, f z ≠ 0 → ∃ i, z ∈ S i) :
    Capped (ν₀) 16 (Eᶜ.indicator f) (((r:ℝ)+1)*H) := by
  have hh (i : Fin (r+1)) := release_early (hf i) (hs i) (le_refl 16)
  unfold Capped at hh
  choose Y hY hy using hh
  refine ⟨fun z => ∑ i, Y i z,?_,?_⟩
  · simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_succ] using
      (Bound.uniform_sum (T:=Y) (by decide : (16:ℕ) ≠ 0) Finset.univ (fun i _ => hY i))
  filter_upwards [ae_all_iff.mpr hy] with z hz
  have hn (i) (_ : i ∈ (Finset.univ : Finset (Fin (r+1)))) : 0 ≤ Y i z :=
    (norm_nonneg _).trans (hz i)
  by_cases he : z ∈ E
  · rw [Set.indicator_of_not_mem (show z ∉ Eᶜ from fun h' => h' he),norm_zero]
    exact Finset.sum_nonneg hn
  rw [Set.indicator_of_mem (Set.mem_compl he)]
  by_cases hv : f z = 0
  · rw [hv,norm_zero]
    exact Finset.sum_nonneg hn
  obtain ⟨i,hi⟩ := hu z he hv
  have hh := hz i
  rw [Set.indicator_of_mem hi] at hh
  exact hh.trans (Finset.single_le_sum hn (Finset.mem_univ _))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_exception {f : (ℕ → Ω) → ℂ} {E : Set (ℕ → Ω)}
    (he : MeasurableSet E) (hf : Capped (ν₀) 128 f H) :
    Capped (ν₀) 16 (E.indicator f) (H*((ν₀).real E)^(7/128:ℝ)) := by
  obtain ⟨F,hF,hf⟩ := hf
  have hh := hF.shorten (by decide : 16 ≤ 128) (by decide) E
  have hu : (1:ℝ)/(16:ℕ)-1/(128:ℕ) = 7/128 := by norm_num
  rw [hu] at hh
  exact release_early ⟨F,hh,ae_mono Measure.restrict_le_self hf⟩ he le_rfl

def cloudRate (m : Method q.setup) := 56*(historyExponent m+512)

theorem slot_rate {h E : ℝ} (nh : 0 ≤ h) (ha : 1 ≤ A) (he : 0 ≤ E)
    (hu : E ≤ Real.exp (-(56*(h+512))*A)) {H : ℝ} (hh : 0 ≤ H) :
    (24*Real.exp A^28*(3*Real.exp ((2*h+60)*A)*H))*E^(7/128:ℝ) ≤ H := by
  have hv : 0 ≤ A := zero_le_one.trans ha
  have hx : 72 ≤ Real.exp (72*A) := by linarith only [ha,Real.add_one_le_exp (72*A)]
  have he' := Real.rpow_le_rpow he hu (by norm_num : (0:ℝ) ≤ 7/128)
  rw [←Real.exp_mul] at he'
  rw [show 24*Real.exp A^28*(3*Real.exp ((2*h+60)*A)*H)*E^(7/128:ℝ) =
    (72*(Real.exp A^28*Real.exp ((2*h+60)*A))*E^(7/128:ℝ))*H by ring]
  refine mul_le_of_le_one_left hh ((mul_le_mul (mul_le_mul_of_nonneg_right hx
    (by positivity)) he' (by positivity) (by positivity)).trans ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  push_cast
  linarith only [mul_nonneg nh hv,hv]

end Board
end Gauge
end Critical.Shield.Method.Vary
