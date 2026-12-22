import Critical.SpatialRestartTilt
import Critical.SpatialRestartAlign
import Critical.TangentSlotPulseLegs
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartScoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartScoreSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartScoreBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartScoreVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

variable {d} in
/-- Pointwise transfer from any earlier safe boundary whose two
returned legs have the prescribed thermal preimages. -/
theorem Panel.relay_bill {hi : i ≤ endIndex}
    (hp : d.Panel hi X) (a : Contact (ℕ → Ω) β) (V : (ℕ → Ω) → Op)
    (heq : a.b.ref.D = (d.site hi).b.ref.D) {θ₁ : ℝ} (ha : a.S ≤ θ₁) {L κ r γ : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hκ : 0 < κ)
    (hγ : 0 ≤ γ) :
    let b := d.site hi
    let T := d.current hi hi X
    let D := L*A/b.S^2
    let E := Real.exp (-(γ*A^2))
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (level s N θ i) →
      ∀ (Z : ℝ), b.S*‖T z‖ ≤ (σ₀)*Z →
      ∀ (x : UnitTorus) (p : PT), dist p.1 x ≤ r → dist p.2 x ≤ r →
        (∀ y ∈ ({p.1,p.2} : Set UnitTorus),
          ∃ f, LocalLeg (Shot.warm_pos b.positive) f y r κ D ∧
            ‖Shot.returned a b z (Shot.normalPulse a y)-f‖ ≤ D*E) →
        ‖Reading.report a.positive (Shot.sandwich a z ((forward (r₀) w.2.1.2.1) X).2.1 (V z)) p‖ ≤
          (σ₀)*(pulsePrice θ₁ b.S L A κ * hp.sum x r κ z + pulseLoss θ₁ b.S L A γ * Z) +
          ‖Reading.jump a z (V z - d.force hi hi X z) p‖ := by
  intro b T D E
  have he : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  filter_upwards [hp.sum_eq] with z hz hs Z hZ x p h₁ h₂ hleg
  obtain ⟨f,hf,huf⟩ := hleg p.1 (by simp)
  obtain ⟨g,hg,hv⟩ := hleg p.2 (by simp)
  have hc := leg_perturb (Shot.warm_pos b.positive) hr hu hκ h₁ h₂ hf hg huf hv he (T z)
  have hs₀ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine (relay_pair a b z heq ((forward (r₀) w.2.1.2.1) X).2.1 (V z)
    (d.force hi hi X z) _ (T z) p rfl (d.current_eq hi hi X z)).trans (add_le_add ?_ le_rfl)
  have he' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.positive.le ha 3) (sq_nonneg b.base)
  exact (mul_le_mul he' hc (norm_nonneg _) (mul_nonneg
    (pow_nonneg (a.positive.le.trans ha) 3) (sq_nonneg _))).trans (leg_price
    (a.positive.trans_le ha) b.positive hs₀ (Shot.Tariff.right b)
      (Real.sqrt_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (hz hs x r κ) hZ)

end Board
end Gauge
end Critical.Shield.Method.Vary
