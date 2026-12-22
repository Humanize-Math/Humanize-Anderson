import Critical.TangentSlotReturn
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotCollectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotCollectorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotCollectorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem joined_over {f : (ℕ → Ω) → ℂ} {S : Set (ℕ → Ω)}
    (hS : MeasurableSet S) (E : Fin (j+1) → Set (ℕ → Ω)) (Q : Fin (j+1) → Prop)
    (hE : ∀ i, MeasurableSet (E i)) (hp : 0 ≤ H)
    (hf : ∀ i, Q i → Capped ((ν₀).restrict (S ∩ E i)) 128 f H)
    (hu : ∀ z ∈ S, ∃ i, Q i ∧ z ∈ E i) :
    Capped ((ν₀).restrict S) 128 f (((j:ℝ)+1)*H) := by
  have hh (i : Subtype Q) := release_early (hf i.1 i.2) (hS.inter (hE i.1)) (le_refl 128)
  unfold Capped at hh
  choose Y hY hy using hh
  refine ⟨fun z => ∑ i, Y i z,?_,?_⟩
  · have hc : Fintype.card (Subtype Q) ≤ j+1 := by
      simpa only [Fintype.card_fin] using Fintype.card_subtype_le Q
    have hu := Bound.uniform_sum (T:=Y) (by decide : (128:ℕ) ≠ 0) Finset.univ (fun i _ => hY i)
    rw [Finset.card_univ] at hu
    exact (hu.mono_measure Measure.restrict_le_self).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp)
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hy), ae_restrict_mem hS] with z hz hs
  have hn (i) (_ : i ∈ (Finset.univ : Finset (Subtype Q))) : 0 ≤ Y i z :=
    (norm_nonneg _).trans (hz i)
  obtain ⟨i,hi,he⟩ := hu z hs
  have hh := hz ⟨i,hi⟩
  rw [Set.indicator_of_mem (show z ∈ S ∩ E i from ⟨hs,he⟩)] at hh
  exact hh.trans (Finset.single_le_sum hn (Finset.mem_univ _))

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure μ] in
theorem paid_response {F G D : (ℕ → Ω) → ℂ} {t U : ℝ} (ht : 0 < t)
    (hf : Capped μ 128 G (H/t^3)) (hd : Capped μ 128 D (U/t^3))
    (h : ∀ z, F z = ((t^3:ℝ):ℂ)*(G z-D z)) : Capped μ 128 F (H+U) := by
  have hh : t^3*(H/t^3 + U/t^3) = H + U := by
    rw [←add_div, mul_div_cancel₀ _ (pow_ne_zero _ ht.ne')]
  refine Capped.mono ((hf.sub hd (by decide)).weighted (pow_nonneg ht.le 3) ?_) hh.le
  exact .of_forall fun z => by
    rw [h, norm_mul, Complex.norm_real,Real.norm_of_nonneg (pow_nonneg ht.le 3)]

end Board
end Gauge
end Critical.Shield.Method.Vary
