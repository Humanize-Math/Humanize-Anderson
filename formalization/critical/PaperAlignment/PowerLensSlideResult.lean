import PaperAlignment.PowerLensSlideUnified
import PaperAlignment.PowerLensSlidePost
import PaperAlignment.PowerLensSlideAvoid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingFinalResult : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4300000
set_option Elab.async false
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
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Alarm.OffBall Alarm.Selection

theorem T_supp_closed_128 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ B₀ : ℝ, ∃ B : ℝ, B₀ < B ∧ ∃ (q : Plan β) (m : Method q.setup),
      q.setup.g = β ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
      ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ᶠ M in atTop, ∀ v o : ℕ,
        ∀ᶠ n : ℕ in atTop, let A := (n:ℝ)
        ∃ s : Gauge W φ m B A,
          ∀ {x₀ : State}, Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∀ {k : ℕ}, k < Tangent.Radii.count N A θ →
          ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x

            (∀ {i} (hi : i ≤ Tangent.Radii.count N A θ), d.mildFullPeak hσ hi X ≠ ⊤) ∧
            (∀ y : ℝ, Tangent.Radii.radius N A θ k ≤ Real.exp y →
              Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) → ∀ e : s.Shot y,
              ∀ {i : ℕ}, k ≤ i → i ≤ k+1 → ∀ (hi : i ≤ Tangent.Radii.count N A θ) (z : PT),
                d.SlidingFront hσ hi X e k a v o H K₀ τ z) ∧
            ∀ {j : ℕ} (hj : j < s.grid.k),
              Tangent.Radii.radius N A θ k ≤ Real.exp (s.grid.logPoint (j+1)) →
              Real.exp (s.grid.logPoint (j+1)) ≤ Tangent.Radii.radius N A θ (k+1) →
              ∀ {i : ℕ}, k ≤ i → i ≤ k+1 → ∀ (hi : i ≤ Tangent.Radii.count N A θ) (z : PT),
                d.SlidingPost hσ hi X hj k a v o H K₀ τ z := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  filter_upwards [sliding_inputs_physical W φ hσ uσ K₀ hK] with β hp
  intro B₀
  obtain ⟨T,ht⟩ := eventually_atTop.1 hp
  obtain ⟨B,hB,hout⟩ := unbounded_switch_choice β (max T (max B₀ 0))
  obtain ⟨ht',hb⟩ := max_lt_iff.mp hB
  obtain ⟨hb₀,hb⟩ := max_lt_iff.mp hb
  obtain ⟨q,m,hq,hr⟩ := ht B ht'.le
  refine ⟨B,hb₀,q,m,hq,?_⟩
  filter_upwards [hr] with R hr
  filter_upwards [hr] with J hr
  intro θ hθ hθ'
  obtain ⟨a,τ,hτ,he⟩ := hr hθ hθ'
  refine ⟨a,τ,hτ,?_⟩
  filter_upwards [he] with M he
  intro v o
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (he v o)] with n he
  intro A
  obtain ⟨s,h⟩ := he
  refine ⟨s,?_⟩
  intro x₀ hx hrun N
  obtain ⟨d,hgood,hd⟩ := h hx hrun
  refine ⟨d,hgood,?_⟩
  intro k hk a₁ b₁ ha₁ hb₁ x X H
  have he := hd hk ha₁ hb₁ x
  refine ⟨fun {_} hi => d.contact_peak_finite hσ he.crude hi,?_,?_⟩
  · intro y hl hu e i hi₁ hi₂ hi z
    exact d.sliding_front (e:=e) hσ uσ X hk hl hu hi₁ hi₂ hi z he
  intro j hj hl hu i hi₁ hi₂ hi z
  have hlo := (Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu
  have ht : s.grid.logPoint (j+1) < s.grid.logPoint s.grid.k :=
    hlo.trans_lt (by
      have hfinal : -β*A = s.grid.logPoint s.grid.k := (final_radius (s.sample 0)).symm
      rw [←hfinal]
      linarith only [s.pos,d.radius_upper hk,mul_le_mul_of_nonneg_right he.small s.pos.le])
  have hj' : j+1 < s.grid.k := lt_of_not_ge fun h => not_le.mpr ht (s.grid.logPoint_mono h)
  have heq := switches_avoid_boundaries s hb hq hout hj' N θ (k+1)
  exact d.sliding_post hσ uσ X hk hi₁ hi₂ hi hj hl (lt_of_le_of_ne hu heq) z he

end Board
end Gauge
end Critical.Shield.Method.Vary
end
