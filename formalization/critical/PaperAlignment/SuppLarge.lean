import PaperAlignment.SuppHeight
import PaperAlignment.CrudeSeparation

/-! For separations beyond the crude threshold the exponential
is strong enough to pass to H_i with no polynomial prefactor. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance suppLargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ



open Alarm.OffBall


private theorem decrease {γ c δ u : ℝ} (hγ : 0 < γ) (hδ : δ ≤ γ/2)
    (hN : (c+1)/γ ≤ A) (ha : 0 ≤ A) (hu : 16*A^2 ≤ u) (hh : 0 ≤ H) :
    Real.exp (c*A-γ*u)*H ≤ Real.exp (-δ*u)*(Real.exp (-A)*H) := by
  rw [←mul_assoc,←Real.exp_add]
  have hi := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hN) ha
  have hn := mul_le_mul_of_nonneg_right hδ
    (show 0 ≤ u by linarith only [hu,sq_nonneg A])
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [hi,hn,mul_le_mul_of_nonneg_left hu hγ.le,mul_nonneg hγ.le (sq_nonneg A)])) hh

theorem paper_supp_large (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) :
    ∃ γ > (0:ℝ), ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {j : ℕ} (hj : j < s.grid.k)
        {t : ℝ} (ht : t ∈ s.grid.arc j), -A ≤ t →
        (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
      ∀ (x : PT) (u : ℝ), 16*A^2 ≤ u →
      ∀ i ≤ Tangent.Radii.count N A θ,
      let μ := (ν₀).restrict (d.room.self_of_nhds.safe j)
      let Z := d.rowEntry hk X hj.le ht x
      let F := Real.exp (-γ*u) * d.paperMajor X H i
      (u*Real.exp t ≤ dist x.1 x.2 → Bound μ 128 Z F) ∧
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (Metric.closedBall x.1 (u*Real.exp t))).space] Y ∧
        Bound μ 128 (fun z => Z z - Y z) F := by
  obtain ⟨γ,hγ,c,_,hloc⟩ := paper_crude_locality W φ m B family (by decide : 0 < 128)
  obtain ⟨δ,hδ,b,_,hsep⟩ := paper_crude_separation W φ m B family (by decide : 0 < 128)
  refine ⟨min (γ/2) (δ/2),lt_min (by positivity) (by positivity),?_⟩
  intro M₀
  filter_upwards [hloc M₀,hsep,eventually_ge_atTop ((c+1)/γ),eventually_ge_atTop ((b+1)/δ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hloc hsep hc hb hN
  intro A θ M C J s w d hM g hw hv X H hf hs k hk j hj t ht ht' hi x u hu i hI μ Z F
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have he := mul_le_mul_of_nonneg_left (d.floor_le_paperMajor hI X hH hN)
    (Real.exp_pos (-(min (γ/2) (δ/2))*u)).le
  constructor
  · intro hd
    have ha : A/2 ≤ -w.1 := by linarith only [hw.1,s.pos]
    have hn : 2*A^2 ≤ u := by linarith only [hu,sq_nonneg A]
    have hu' := (hsep d ha hv X hf hs hk hj ht x u hn hd).2
    exact (hu'.bound (d.rowEntry_measured hk X hj.le ht x)).mono
      ((decrease hδ (min_le_right _ _) (hb.trans d.fit.low) s.pos.le hu hH).trans he)
  obtain ⟨Y,hY,hy⟩ := hloc d hM g hw hv X hf hs hk hj ht ht' hi x u hu
  exact ⟨Y,hY,(hy _ (by decide : 128 ≤ 2*128)).mono
    ((decrease hγ (min_le_left _ _) (hc.trans d.fit.low) s.pos.le hu hH).trans he)⟩

#print axioms paper_supp_large
end Board
end Gauge
end Critical.Shield.Method.Vary
