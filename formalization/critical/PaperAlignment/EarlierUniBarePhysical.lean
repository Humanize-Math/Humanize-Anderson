import PaperAlignment.EarlierUniBareScale
import PaperAlignment.EarlierUniBothPhysical

/-! The physical initial estimate needs no additional locality or regularity hypotheses. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniBarePhysicalUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
local notation "pairs" => ((ℕ → Ω) × (ℕ → Ω))
variable {σ U γ η δ ξ K₂ D F S H : ℝ} {hσ : 0 < σ}
variable {Λ Λ' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}
variable {d} {e} {X : TangentV} {ρ c : ℕ}

theorem SensorSetup.uni_initial_payment {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hρ : ρ ≠ 0) (hK : 2*K₂ ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ n f : ℕ, ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1/100 →
    ∃ (c : ℕ) (D₀ γ η : ℝ), 1 ≤ D₀ ∧ 0 < γ ∧ 0 < η ∧
    ∀ᶠ N in atTop,
    ∀ {A θ C M : ℝ} {x₀ : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
      Through (s.sample x₀) P (-β*A) (2*R) →
      ∃ Λ' : Set (ℕ → Ω), MeasurableSet Λ' ∧
        (ν₀).real Λ' ≤ 3 * Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
        ∀ {k : ℕ}, k < Tangent.Radii.count N A θ → ∀ {y : ℝ},
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        Real.exp y ≤ (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0 →
        ∀ (e : s.Shot y) {Λ : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ}, d.BareObservation e Λ n Y →
          d.BriefBare e hσ Λ n Y ∧
          ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
            d.UniStartAt e hσ ρ c X Λ Λ' H γ η D₀ K₂ := by
  obtain ⟨D,G,L,α,hD,hG,hL,hα,hr⟩ := g.uni_rate_physical hB family hT hh hδ hβ
  filter_upwards [hr] with R hr
  filter_upwards [hr] with J hr n f σ hσ uσ
  obtain ⟨a⟩ := short_initial_lenses q hσ uσ
  obtain ⟨r,hfar⟩ := uni_start_prepared (uσ.trans (by norm_num)) W φ m hB family.profiles a
  obtain ⟨D₀,J₀,F,δ,l,hD₀,hJ₀,hF,hd,hnear⟩ :=
    uni_first_prepared hσ uσ W φ m hB family n hD hG hL hα
  obtain ⟨c,hc⟩ := uni_first_prices a uσ J₀ F (f*2+4) ((f*2+4)*l) ((f*2+4)*r)
  let γ := a.γ/2
  let η := uniFirstExponent n δ γ
  have hg : 0 < γ := half_pos a.pos
  have hD₁ := hD.trans hD₀
  refine ⟨c,D₀,γ,η,hD₁,hg,uni_first_exponent_pos _ hd hg,?_⟩
  have hp := Nat.pos_of_ne_zero hρ
  filter_upwards [hr,hfar ρ hp,hnear ρ hp,hc,uni_first_unfloor m hK c,
    eventually_ge_atTop ((Room.focusedExponent m - 21)/η),eventually_ge_atTop (10:ℝ)]
    with N hr hfar hnear hc hrem hn ha A θ C M x₀ s d hreg hx hrun
  obtain ⟨Λ',F',hm,hp',hw⟩ := hr d hreg hx hrun
  refine ⟨Λ',hm,hp',?_⟩
  obtain ⟨hw₀,hg₀,hq⟩ := d.earlier_board_strength hx
  obtain ⟨hS,hprice⟩ := hc A d.fit.low
  intro k hk y hl hu hshort e Λ Y hb
  have hu' : (d.point e).S ≤ 1 := by
    rw [d.point_time]
    exact pow_le_one₀ (Real.exp_pos _).le (hu.trans ((Real.log_nonpos_iff (d.fit.pos hk).le).mp
      ((d.radius_upper hk).trans (by linarith only [s.pos]))))
  have hbare := brief_bare hσ (uσ.trans (by norm_num)) hu' hb
  refine ⟨hbare,?_⟩
  intro a₁ b₁ ha₁ hb₁ x X H
  have hX := d.trial_budget_floor hw₀ hreg hg₀ hq ha₁ hb₁
    (scale_floor (ha.trans d.fit.low)).1.le (Nat.floor_le s.pos.le) x
  have hs := uni_start_rows_normalized (e:=e) a hX hprice
    (hfar d (neg_neg A) hx f hk y e hl hu hshort X hX)
  exact uni_start_scaled hρ hX hbare hD₁ hd hg hS (hn.trans d.fit.low) (hrem A d.fit.low)
    (hnear d hreg hx f hk y e hl hu hshort hb (hw hk hl hu e)) hs


end Board
end Gauge
end Critical.Shield.Method.Vary
end