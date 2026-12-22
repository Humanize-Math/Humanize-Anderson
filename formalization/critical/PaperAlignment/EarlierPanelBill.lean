import PaperAlignment.EarlierTrueJoin
import PaperAlignment.EarlierPanelLeg
import PaperAlignment.EarlierPanelRMS

/-! The price of the old part at arbitrary endpoints, in the true radius. -/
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


variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {d} {X : TangentV} {r κ : ℝ} {e : s.Shot y} {g : TrueRule q}
local notation "σ₀" => scaling w A (r₀) X

def Panel.paired {hi : i ≤ endIndex} (hp : d.Panel hi X) (p : PT)
    (r κ : ℝ) (z : ℕ → Ω) :=
  tapered (ν₂) (earlierPairFee p r κ) (fun u => hp.read u z)

theorem Panel.paired_eq {hi : i ≤ endIndex} (hp : d.Panel hi X) :
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (ind i) → ∀ (p : PT) (r κ : ℝ),
      hp.paired p r κ z = ((d.site hi).S^3/(σ₀)) *
        Real.sqrt (Shot.Thermal.energy (Shot.warm_pos (d.site hi).positive)
          (d.current hi hi X z) (taperLeg p.1 r κ) (taperLeg p.2 r κ)) := by
  filter_upwards [hp.actual] with z hz h p r κ
  unfold Panel.paired
  simp_rw [hz,Set.indicator_of_mem h]
  exact earlier_report_tapered (d.site hi).positive _ p r κ (Shot.factor_pos A (r₀) w.2.1.2.1 X)

theorem Panel.paired_bill {hi : i ≤ endIndex} (hp : d.Panel hi X)
    (hu : Alarm.Thermal.Slender y) (g : TrueRule q) (e : s.Shot y) :
    let b := d.site hi
    let T := d.current hi hi X
    let a := d.point e
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (ind i) →
      ∀ (p : PT) (z' : ℕ → Ω),
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g u z z') →
      ‖d.pointOld e hi X z p‖ ≤ (σ₀) * (pulsePrice a.S b.S (g.L*A^2) A g.κ *
        hp.paired p (Real.exp y) g.κ z) + pulseLoss a.S b.S (g.L*A^2) A g.γ * (b.S*‖T z‖) := by
  intro b T a
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg g.hγ.le (sq_nonneg _)))
  filter_upwards [hp.paired_eq] with z hz hs p z' hc
  obtain ⟨f,hf,huf⟩ := (hc p.1 (by simp)).1
  obtain ⟨u,hg,hv⟩ := (hc p.2 (by simp)).1
  rw [show g.L*A^3 = g.L*A^2*A by ring] at hf hg huf hv
  have h := earlier_leg_perturb (Shot.warm_pos b.positive) (Real.exp_pos _) hu.1 g.hκ
    hf hg huf hv he (T z)
  have hs₀ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  rw [d.point_norm e hi X z p]
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg a.positive.le 3)
    (sq_nonneg _))).trans ((leg_price a.positive b.positive hs₀ (Shot.Tariff.right b)
      (Real.sqrt_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (hz hs p (Real.exp y) g.κ)
      (show b.S*‖T z‖ ≤ (σ₀)*((b.S*‖T z‖)/(σ₀)) by rw [mul_div_cancel₀ _ hs₀.ne'])).trans_eq ?_)
  unfold pulsePrice pulseLoss
  rw [mul_add,mul_left_comm (σ₀) (_*Real.exp _) (_/(σ₀)),mul_div_cancel₀ _ hs₀.ne']

end Board
end Gauge
end Critical.Shield.Method.Vary