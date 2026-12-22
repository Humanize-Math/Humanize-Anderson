import Critical.SpatialWindowAbsorb
import Critical.AnnulusFrozenBook
import Critical.AnnulusFrozenVersion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




open Even.Pieces
variable {lo D e : ℕ} {a₁ : ℝ} {S : Set (ℕ → Ω)}
local notation "active₀" => Room.frozenSafe (h₀) (level s N θ (j+1))
local notation "ν₁" => Measure.restrict (ν₀) (active₀)

def WideMargin (A θ : ℝ) (D v : ℕ) :=
  ∀ {H σ : ℝ}, 0 ≤ H → 0 ≤ σ → σ ≤ Real.exp ((27/2)*A)*H →
    (∀ L : ℝ, σ*A^(overhead θ D)*Real.exp (L*A) ≤ Real.exp ((L+14)*A)*H) ∧
    σ*A^(overhead θ D)*Real.exp (-15*A)+σ*A^(overhead θ D)*Real.exp (-15*A)
      ≤ (A^(36+v))⁻¹*H

theorem wide_margin (θ : ℝ) (D v : ℕ) :
    ∀ᶠ A : ℝ in atTop, Price A D 15 ∧ WideMargin A θ D v :=
  (eventual_price D 15).and (Even.Pieces.flexible_absorb (overhead θ D) v)

variable {σ : ℝ}
theorem wide_cut (h : d.Register J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.Restarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : WideMargin A θ D v)
    (hh : 0 ≤ H) (hσ : 0 ≤ σ) (hs : σ ≤ Real.exp ((27/2)*A)*H)
    (ha : σ*a₁ ≤ A^e * H)
    {Y Z : (ℕ → Ω) → ℝ} (hS : MeasurableSet S)
    (hz : d.NextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z)
    (hy : ∀ᵐ z ∂(ν₀).restrict S, z ∉ E → ‖Y z‖ ≤ σ*‖Z z‖) :
    PiecesAt s l (overhead θ D + e) v (L+14) H ((S \ E).indicator Y) := by
  apply (d.terminal_price h b hz).paid hσ s.pos.le ha (hm hh hσ hs)
  filter_upwards [(ae_restrict_iff' hS).mp hy] with z h'
  by_cases hi : z ∈ S \ E
  · rw [Set.indicator_of_mem hi]
    exact h' hi.1 hi.2
  rw [Set.indicator_of_not_mem hi,norm_zero]
  exact mul_nonneg hσ (norm_nonneg _)


theorem wide_ahead (h : d.Register J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.Restarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : WideMargin A θ D v)
    (hh : 0 ≤ H) (hσ : 0 ≤ σ) (hs : σ ≤ Real.exp ((27/2)*A)*H)
    (ha : σ*a₁ ≤ A^e * H) (he : MeasurableSet E)
    (hi : i < s.grid.k) (hi' : i ≤ level s N θ (j+1))
    (hf : ∀ y, ∃ Z, d.NextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
      ∀ᵐ z ∂ν₁, z ∉ E → ‖frozenEntry s i (σ₀) (d.frozenOld h.last X hi) y z‖ ≤ σ*‖Z z‖) :
    frozenAhead s i l (overhead θ D + e) v (L+14) H (σ₀) (ν₁) E (d.frozenOld h.last X hi) := by
  intro y
  have hS := (h₀).frozenSafe_meas (s.scheduled d.fit d.small h.last).bound
  have hT : AEStronglyMeasurable (d.frozenOld h.last X hi) (ν₁) :=
    (d.motion ((pause_le s N θ (j+1) i).trans h.last) X).frozen_sandwich_meas d.room (v₀) hi hi'
  let T := hT.mk (d.frozenOld h.last X hi)
  let Y := frozenEntry s i (σ₀) T y
  have hy : Measurable Y := frozenEntry_meas hT.stronglyMeasurable_mk y
  obtain ⟨Z,hz,hy'⟩ := hf y
  refine ⟨((active₀) \ E).indicator Y,hy.indicator (hS.diff he),
    d.wide_cut h b hm hh hσ hs ha hS hz ?_,?_⟩
  · filter_upwards [hT.ae_eq_mk,hy'] with z hq hf
    intro hx
    dsimp only [Y,T,frozenEntry]
    rw [← hq]
    exact hf hx
  filter_upwards [hT.ae_eq_mk,ae_restrict_mem hS] with z hq hm'
  intro hx
  rw [Set.indicator_of_mem (show z ∈ (active₀) \ E from ⟨hm',hx⟩)]
  dsimp only [Y,T,frozenEntry]
  rw [← hq]


theorem wide_history (h : d.Register J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.Restarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : WideMargin A θ D v)
    (hh : 0 ≤ H) (hσ : 0 ≤ σ) (hs : σ ≤ Real.exp ((27/2)*A)*H)
    (ha : σ*a₁ ≤ A^e * H) (he : MeasurableSet E)
    (hl : l < level s N θ (j+1)) (hp : RateProbes s K)
    (hf : ∀ x, ∃ Z, d.NextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
      ∀ᵐ z ∂ν₁, z ∉ E → ‖d.frozenRecent h.last X i l z x‖ ≤ σ*‖Z z‖) :
    frozenHistory s l (overhead θ D + e) v (L+14) H (ν₁) E (d.frozenRecent h.last X i l) := by
  have hS := (h₀).frozenSafe_meas (s.scheduled d.fit d.small h.last).bound
  let T := (active₀) \ E
  have hT : MeasurableSet T := hS.diff he
  obtain ⟨F,hF,hg,hb,hv⟩ := d.recent_meas (X:=X) h.last i hl hp
  let Y (z) (x) := T.indicator (fun z => F z x) z
  have hy : Measurable (Function.uncurry Y) := by
    have hu := hF.indicator (hT.preimage (show Measurable (@Prod.fst (ℕ → Ω) UnitTorus) from measurable_fst))
    simpa only [Y,Function.uncurry, Set.indicator, Set.mem_preimage] using hu
  refine ⟨Y,⟨hy,fun z x => Set.indicator_nonneg (fun _ _ => hg _ _) z,?_,?_⟩,?_⟩
  · intro z
    obtain ⟨c,hc⟩ := hb z
    refine ⟨max c 0,fun x => ?_⟩
    by_cases hz : z ∈ T
    · exact (Set.indicator_of_mem hz _).trans_le ((hc x).trans (le_max_left _ _))
    exact (Set.indicator_of_not_mem hz _).trans_le (le_max_right _ _)
  · intro x
    obtain ⟨Z,hz,hy'⟩ := hf x
    apply d.wide_cut h b hm hh hσ hs ha (Y:=fun z => F z x) (E:=E) hS hz
    filter_upwards [hv,hy'] with z hq hf
    intro hx
    rw [hq]
    exact hf hx
  filter_upwards [hv,ae_restrict_mem hS] with z hq hz
  intro hx x
  dsimp only [Y]
  rw [Set.indicator_of_mem (show z ∈ T from ⟨hz,hx⟩),hq]

end Board
end Gauge
end Critical.Shield.Method.Vary
