import PaperAlignment.CrudeReach
import PaperAlignment.CrudeSeparationCost

/-! Quadratic onset, arbitrary dimensionless separation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeSeparationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem paper_crude_separation (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hp : 0 < p) :
    ∃ γ > (0:ℝ), ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A θ M : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 → ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {j : ℕ} (hj : j < s.grid.k)
        {t : ℝ} (ht : t ∈ s.grid.arc j) (x : PT) (u : ℝ),
        2*A^2 ≤ u → u*Real.exp t ≤ dist x.1 x.2 →
        Capped ((ν₀).restrict (d.room.self_of_nhds.safe j)) (2*p) (d.rowEntry hk X hj.le ht x)
          (Real.exp (c*A-γ*u)*H) ∧
        Capped ((ν₀).restrict (d.room.self_of_nhds.safe j)) p (d.rowEntry hk X hj.le ht x)
          (Real.exp (c*A-γ*u)*H) := by
  obtain ⟨γ,hγ,hy⟩ := Room.wide_aperture q Ω
  obtain ⟨c,hc,he⟩ := high_moments W φ m B family.profiles hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hy.and (switch_ready W φ m B))
  refine ⟨γ/4,by positivity,c+232,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop T,eventually_ge_atTop (32769:ℝ)] with N h hT' hN
  intro A θ M s w d ha hw X H hf hs k hk j hj t ht x u hu hd
  have hA := hN.trans d.fit.low
  have hm : 32769 ≤ A^2 := hA.trans (le_self_pow₀ (by linarith only [hA]) (by decide))
  have hR : Real.exp t ≤ u/2/32769*Real.exp t :=
    le_mul_of_one_le_left (Real.exp_pos _).le
      ((one_le_div (by norm_num : (0:ℝ) < 32769)).mpr (by linarith only [hm,hu]))
  have hD : 32769*(u/2/32769*Real.exp t) < dist x.1 x.2 := by
    linarith only [hR,Real.exp_pos t,hd]
  obtain ⟨h₁,h₂⟩ := hT A (hT'.trans d.fit.low)
  have he := h₁ d.room.self_of_nhds hj.le ht (h₂ s) (u/2)
    (by linarith only [hu]) (by linarith only [hD,torus_pair_dist x])
  have hh : 0 < H := pos_of_mul_pos_right
    (lt_of_lt_of_le (Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X) hs) (Real.exp_pos _).le
  have hb := (d.distant_row hk hj ht x (h d ha hw X hf hs) (by omega) he hR hD hh).mono
    (separation_exp (by linarith only [hA]) hh.le)
  have hi := h d ha hw X hf hs
  have hl : d.Higher X p H c := by
    refine ⟨hi.1,?_,?_⟩
    · intro l hl
      obtain ⟨Y,hY,hz⟩ := hi.2.1 l hl
      exact ⟨Y,hY.limit (by omega),hz⟩
    intro i hi' l hl
    obtain ⟨Y,hY,hz⟩ := hi.2.2 hi' l hl
    exact ⟨Y,hY.limit (by omega),hz⟩
  exact ⟨hb,(d.distant_row hk hj ht x hl hp.ne' he hR hD hh).mono
    (separation_exp (by linarith only [hA]) hh.le)⟩

#print axioms paper_crude_separation
end Board
end Gauge
end Critical.Shield.Method.Vary
