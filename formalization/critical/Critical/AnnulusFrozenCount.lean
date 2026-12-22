import Critical.AnnulusFrozenFork
import Critical.AnnulusBallSpread
import Critical.AnnulusFrozenLedger
import Critical.AnnulusEvenCell
import Critical.AnnulusHeatCondition

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenCountFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance annulusFrozenCountSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenCountBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem window_weight (hk : k ≤ endIndex) (hw : w ∈ Plate β J A)
    (hb : ∀ i < k, ∀ hi : i ≤ endIndex, d.Calibrated hi)
    {r : ℝ} (hr : 0 < r) (x t : UnitTorus) (T : Finset (Marker N A θ k × Marker N A θ k))
    (hT : T ⊆ (d.pairs hk).active)
    (L : Marker N A θ k × Marker N A θ k → ℝ)
    (hL : ∀ i ∈ T, ‖L i‖ ≤ 1) (hs : ∀ i ∈ T, L i ≠ 0 →
      dist x (place i.1 t) < r/lattice N A θ k i.1.1.1) :
    totalWeight (d.pairs hk) T L ≤ volumePrice k (annulus N θ) r * (4*A) := by
  classical
  have ha := s.pos
  let V := T.filter (fun i => L i ≠ 0)
  have hV : V ⊆ hits (lattice N A θ k) (annulus N θ) x t r := by
    intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hT hi,hs i hi h⟩
  have hc : (V.card:ℝ) ≤ volumePrice k (annulus N θ) r :=
    (Nat.cast_le.mpr (Finset.card_le_card hV)).trans (hit_count (d.grids hk) x t hr)
  let f (i : Marker N A θ k × Marker N A θ k) :=
    ‖L i‖ * ‖-(d.pairs hk).weight i.1 i.2 / (d.pairs hk).denom i.1‖
  change (∑ i ∈ T, f i) ≤ _
  rw [← Finset.sum_subset (show V ⊆ T from Finset.filter_subset _ _) (by
    intro i hi h
    have hz : L i = 0 := by
      by_contra hn
      exact h (Finset.mem_filter.mpr ⟨hi,hn⟩)
    simp [f,hz])]
  refine le_trans (Finset.sum_le_card_nsmul V f (4*A) ?_) ?_
  · intro i hi
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (hL i (Finset.mem_filter.mp hi).1)) ?_
    rw [neg_div,norm_neg,Real.norm_eq_abs]
    exact d.pricing hw hk hb i.1.1.1
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem window_polynomial (hc : (k:ℝ) ≤ A) (D : ℕ) :
    volumePrice k (annulus N θ) (A^D) * (4*A) ≤ A^(4*D+11) := by
  have hp := s.pos
  have h₁ : 1 ≤ A := by linarith only [s.large]
  have hu : (2:ℝ)*annulus N θ ≤ A := by
    unfold annulus
    have hN := zero_lt_one.trans d.fit.positive
    have hs := Nat.floor_le (by positivity : 0 ≤ N^(θ/2)/2)
    have hq := (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
      (show θ/2 ≤ 1 by linarith only [d.fit.power_le])).trans_eq (Real.rpow_one N)
    linarith only [hs,hq,d.fit.low]
  have hv : 2*A^D+1 ≤ A^D*A := by
    nlinarith only [one_le_pow₀ h₁ (n:=D),mul_le_mul_of_nonneg_left
      (show 3 ≤ A by linarith only [s.large]) (pow_nonneg hp.le D)]
  have he : 4*A ≤ A^2 := by nlinarith only [s.large]
  refine (mul_le_mul (mul_le_mul hc (mul_le_mul (pow_le_pow_left₀ (by positivity) hv 4)
    (pow_le_pow_left₀ (by positivity) hu 4) (by positivity) (by positivity))
      (by positivity) hp.le) he (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add,mul_comm 4 D,pow_mul]
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
