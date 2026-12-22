import PaperAlignment.EarlierRule
import PaperAlignment.EarlierPoint

/-! Recover the earlier row by a weighted integral at the true observation scale. -/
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

variable {X : TangentV}
local notation "σ₀" => scaling w A (r₀) X

variable {d} in
theorem Panel.true_bill {hi : i ≤ endIndex} (hp : d.Panel hi X) (g : TrueRule q)
    (hA : 2 ≤ A) :
    let b := d.site hi
    let T := d.current hi hi X
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind i) →
      ∀ (Z : ℝ), b.S*‖T z‖ ≤ (σ₀)*Z →
      ∀ (y : ℝ) (e : s.Shot y), ind i ≤ s.grid.firstFace y →
      let a := d.point e
      let r := Real.exp y
      Alarm.Thermal.Slender y → 4*b.S ≤ a.S →
      ∀ (x : UnitTorus) (p : PT), dist p.1 x ≤ r → dist p.2 x ≤ r →
        (∀ t ∈ ({p.1,p.2} : Set UnitTorus),
          (h₀).Vacant z t (A^2*r) (2*(b.S/16)) (ind i) (s.grid.firstFace y)) →
        ‖d.pointOld e hi X z p‖ ≤ (σ₀)*
          (pulsePrice a.S b.S (g.L*A^2) A g.κ * hp.sum x r g.κ z +
            pulseLoss a.S b.S (g.L*A^2) A g.γ * Z) := by
  intro b T
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg g.hγ.le (sq_nonneg _)))
  filter_upwards [hp.sum_eq] with z hz hs Z hZ y e ht a r hl hb x p h₁ h₂ hleg
  have hr : 0 < r := Real.exp_pos _
  have hw := g.solve (h₀) ht e.bound (s.scheduled d.fit d.small hi).arc e.arc hA hl hb
  obtain ⟨f,hf,huf⟩ := (hw p.1 z (hleg p.1 (by simp))).1
  obtain ⟨u,hg,hv⟩ := (hw p.2 z (hleg p.2 (by simp))).1
  rw [show g.L*A^3 = g.L*A^2*A by ring] at hf hg huf hv
  have hc := leg_perturb (Shot.warm_pos b.positive) hr hl.1 g.hκ h₁ h₂ hf hg huf hv he (T z)
  have hs₀ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  rw [d.point_norm e hi X z p]
  exact (mul_le_mul_of_nonneg_left hc (mul_nonneg (pow_nonneg a.positive.le 3)
    (sq_nonneg _))).trans (leg_price a.positive b.positive hs₀ (Shot.Tariff.right b)
      (Real.sqrt_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (hz hs x r g.κ) hZ)

#print axioms Panel.true_bill
end Board
end Gauge
end Critical.Shield.Method.Vary