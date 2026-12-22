import Critical.AnnulusHeatBill

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularHeatEventFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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

namespace Board
variable (b : Board s w N θ C) {k : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r" => Tangent.Radii.radius N A θ
local notation "h₀" => b.room.self_of_nhds
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)


/-- Use only the faces required for the measurement. The dynamics beyond
this time do not enter the truncation event. -/
def createAt (f : Fit N A θ) (hu : β ≤ 1/100000000) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hg : ∀ {k}, k ≤ Tangent.Radii.count N A θ →
      Prepared (lattice N A θ k) (annulus N θ) A (Tangent.Radii.window N C))
    {E : Set (ℕ → Ω)} (he : MeasurableSet E)
    (j : ℕ) (hj : j ≤ s.grid.k) (hl : ∀ i < (endIndex), level s N θ i ≤ j) :
    Board s w N θ C where
  fit := f
  small := hu
  room := hw
  grids := hg
  good := hw.self_of_nhds.safe j ∩ E
  measured := (hw.self_of_nhds.safe_meas hj).inter he
  safe i hi z hz := by
    have hh := hl i hi
    refine fun hy => hz.1 ?_
    rcases hy with hy | hy
    · exact Or.inl hy
    obtain ⟨l,hℓ,hz⟩ := Set.mem_iUnion₂.mp hy
    exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨l,Finset.mem_range.mpr ((Finset.mem_range.mp hℓ).trans_le hh),hz⟩)

def create (f : Fit N A θ) (hu : β ≤ 1/100000000) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hg : ∀ {k}, k ≤ Tangent.Radii.count N A θ →
      Prepared (lattice N A θ k) (annulus N θ) A (Tangent.Radii.window N C))
    {E : Set (ℕ → Ω)} (he : MeasurableSet E) : Board s w N θ C :=
  createAt f hu hw hg he ((Finset.range ((endIndex)+1)).sup (level s N θ))
    (Finset.sup_le fun _ hi => (s.scheduled f hu (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).bound)
    (fun _ hi => Finset.le_sup (f:=level s N θ) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)))

theorem create_good_of_monotone (f : Fit N A θ) (hu : β ≤ 1/100000000) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hg : ∀ {k}, k ≤ Tangent.Radii.count N A θ →
      Prepared (lattice N A θ k) (annulus N θ) A (Tangent.Radii.window N C))
    {E : Set (ℕ → Ω)} (he : MeasurableSet E)
    (hl : ∀ i ≤ (endIndex), level s N θ i ≤ level s N θ (endIndex)) :
    (create f hu hw hg he).good = hw.self_of_nhds.safe (level s N θ (endIndex)) ∩ E := by
  have heq : (Finset.range ((endIndex)+1)).sup (level s N θ) = level s N θ (endIndex) :=
    le_antisymm (Finset.sup_le fun _ hi => hl _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (Finset.le_sup (f:=level s N θ) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  exact congrArg (fun l => hw.self_of_nhds.safe l ∩ E) heq

theorem small_cutoff (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ C J} {s : Gauge W φ m B A} {w : Input}
      (b : Board s w N θ C), w ∈ Plate β J A →
      b.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
  have ht : Tendsto (fun n : ℝ => Real.exp (-n)*φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const φ.radius
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with N hn
  intro A θ C J s w b hp
  rw [Room.data,record_scale]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (b.fit.low.trans hp.1))) φ.radius_nonneg) hn

end Board
end Gauge
end Critical.Shield.Method.Vary
