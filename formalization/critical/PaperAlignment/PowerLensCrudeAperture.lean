import PaperAlignment.PowerLensCrudeTest
import PaperAlignment.PowerCrudeTail
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulCrudeAperturebriefApertureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source

local notation "τ₀" => s.grid.logPoint (j+1)


open Shot

/-- Control both tagged ends of the differentiated resolvent by actual
heat sources.  The unbounded kinetic derivative is costed in the graph norm. -/
theorem lens_wide_aperture {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) (q : Plan β) (Ω : Type) [MeasurableSpace Ω] :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
      Board.ReadySwitch s → ∀ u : ℝ, A^2 ≤ u → 9*(256*(u/32769*Real.exp y)) ≤ 1 →
      BriefSlot (h.contact hj hy) hτ (u/32769*Real.exp y) (Real.exp A^21)
        (Real.exp (-(γ*u))) := by
  obtain ⟨γ,hγ,hy⟩ := brief_linear_aperture hτ huτ q Ω
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hy,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (7/γ)]
    with A ha hA hg P W φ B m s w h j hj y ht hs u hu he
  refine ha h hj ht hs u ((le_self_pow₀ hA (by decide : (2:ℕ) ≠ 0)).trans hu) ?_ he
  have hh : 7 ≤ γ*A := by rw [mul_comm];exact (div_le_iff₀ hγ).mp hg
  exact (mul_le_mul_of_nonneg_right hh s.pos.le).trans (by
    rw [mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_left hu hγ.le)

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulCrudeTailcrudeTailGlobalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2600000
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


variable {σ : ℝ} (hσ : 0 < σ)
theorem lens_crude_separation_global (uσ : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
        Capped ν₀ (2*p) (d.shortRowEntry hσ hk X hj.le ht x)
          (Real.exp (c*A-γ*u)*H) ∧
        Capped ν₀ p (d.shortRowEntry hσ hk X hj.le ht x)
          (Real.exp (c*A-γ*u)*H) := by
  obtain ⟨γ,hγ,hy⟩ := Room.lens_wide_aperture hσ uσ q Ω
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
  have hb := (d.lens_distant_row_global hσ hk hj ht x (h d ha hw X hf hs) (by omega) he hR hD hh).mono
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
  exact ⟨hb,(d.lens_distant_row_global hσ hk hj ht x hl hp.ne' he hR hD hh).mono
    (separation_exp (by linarith only [hA]) hh.le)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary

