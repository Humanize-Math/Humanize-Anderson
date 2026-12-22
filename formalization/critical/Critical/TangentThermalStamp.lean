import Critical.TangentThermalCooled

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalStampFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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
variable {g H : ℝ}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "Z" => ℕ → Ω

open Tangent.Even

open Shot.Thermal
local notation "H₀" => UnitTorusL2


def stamp (hi : j ≤ endIndex) (X : TangentV) (a : Contact (ℕ → Ω) β)
    (p : PT) (z : ℕ → Ω) : ℂ :=
  let b := d.site hi
  ((b.base^2:ℝ):ℂ)*⟪Shot.cooled a b p.1 z,d.current hi hi X z (Shot.cooled a b p.2 z)⟫_ℂ

theorem stamp_price {δ : ℝ} (hd : 0 < δ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {q : Plan δ} {m : Method q.setup}
      {N θ M A B : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M)
      {i l : ℕ} (hi : i ≤ Tangent.Radii.count N A θ) (X : TangentV)
      (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → 4*(d.site hi).S ≤ radiusTime t →
      ∀ p : PT,
        let a := d.room.self_of_nhds.contact hl ht
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict
          (d.room.self_of_nhds.safe (level s N θ i))) 128 (d.stamp hi X a p)
          (B₀*(radiusTime t/(d.site hi).S)^5*d.charge hi X/(radiusTime t)^3) := by
  obtain ⟨C,κ,hC,hκ,hf⟩ := Shot.cooled_price hd
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C^2*radialCost hκ,mul_nonneg (sq_nonneg _) (radialCost_nn hκ),?_⟩
  intro Ω _ _ _ P W φ q m N θ M A B w s d i l hi X hl t ht hs he p a
  let b := d.site hi
  have ha : Alarm.Thermal.Slender (-a.s) := by
    change Alarm.Thermal.Slender (-(-t))
    rwa [neg_neg]
  have hw : Real.exp (-a.s) = Real.exp t := by
    change Real.exp (-(-t)) = _
    rw [neg_neg]
  have hy : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hv := b.positive
  have hh (x : UnitTorus) (z : ℕ → Ω) :
      LocalLeg (Shot.warm_pos b.positive) (Shot.cooled a b x z) x (Real.exp t) κ (C/b.S^2) := by
    rw [← hw]
    exact hf a b d.room.self_of_nhds.cube rfl rfl ha (he.trans_eq hy.symm) z
      (d.room.self_of_nhds.prior_prepared hl ht (Real.exp_pos _) rfl z) x
  have hD : 0 ≤ C/b.S^2 := by positivity
  have hz := d.charged_pair hi X (F := Shot.cooled a b p.1) (G := Shot.cooled a b p.2)
    le_rfl hκ (Real.exp_pos t) hs.1 hD hD (.of_forall (hh p.1)) (.of_forall (hh p.2))
  have hb : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  refine (hz.weighted (g := d.stamp hi X a p) (inv_nonneg.mpr hv.le) ?_).mono ?_
  · filter_upwards with z
    unfold stamp
    dsimp only
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (pow_nonneg b.positive.le _),
        ← mul_assoc,show b.S⁻¹*b.S^3 = b.S^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · change b.S⁻¹*(C/b.S^2*(C/b.S^2)*(radialCost hκ*Real.exp t^4*d.charge hi X)) ≤
      C^2*radialCost hκ*(radiusTime t/b.S)^5*d.charge hi X/radiusTime t^3
    unfold radiusTime
    exact le_of_eq (by field_simp; ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
