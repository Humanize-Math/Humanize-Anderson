import PaperAlignment.EarlierUniRectScale
import PaperAlignment.EarlierUniPinnedEvent
import PaperAlignment.EarlierUniScalarEvent
import PaperAlignment.EarlierUniScalarBudget

/-! The simultaneous local comparison survives calibration, integer rescaling and genuine scalar trials. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectBareUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem SensorSetup.rect_initial_payment {u : ℝ} (g : SensorSetup W φ m B K u)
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
            d.RectStartAt e hσ ρ c X Λ Λ' H γ η D₀ K₂ := by
  obtain ⟨D,G,L,α,hD,hG,hL,hα,hr⟩ := g.pinned_rate_physical hB family hT hh hδ hβ
  filter_upwards [hr] with R hr
  filter_upwards [hr] with J hr n f σ hσ uσ
  obtain ⟨a⟩ := short_initial_lenses q hσ uσ
  obtain ⟨r,hfar⟩ := uni_start_prepared (uσ.trans (by norm_num)) W φ m hB family.profiles a
  obtain ⟨D₀,J₀,F,δ,l,hD₀,hJ₀,hF,hd,hnear⟩ :=
    rect_first_prepared hσ uσ W φ m hB family n hD hG hL hα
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
  exact rect_start_scaled hρ hX hbare hD₁ hd hg hS (hn.trans d.fit.low) (hrem A d.fit.low)
    (hnear d hreg hx f hk y e hl hu hshort hb (hw hk hl hu e)) hs

local notation "n₀" => (⌊A⌋₊:ℝ)
def RectInitial (d : Board s w N θ M) (e : s.Shot y) {σ : ℝ} (hσ : 0 < σ)
    (ρ c : ℕ) (X : TangentV) (Λ Λ' : Set (ℕ → Ω)) (H γ η D K₂ : ℝ) :=
  d.PinnedInitial e hσ ρ c X Λ Λ' H γ η D K₂ ∧
  ∃ E : Set (ℕ → Ω), MeasurableSet E ∧ (ν₀).real Eᶜ ≤ 0 ∧
  ∀ (p : PT) {U : ℝ}, D*Real.exp y ≤ U →
    d.RectStartDifference e hσ ρ X Λ Λ' E p U
      (((n₀)^c*Real.exp (-(η*(U/Real.exp y)))+Real.exp (-K₂*(n₀)))*H)

theorem rect_integer_initial (hH : 0 ≤ H) (hpow : A^j ≤ (n₀)^c)
    (h : d.RectStartAt e hσ ρ j X Λ Λ' H γ η D (max 0 K₂)) :
    d.RectInitial e hσ ρ c X Λ Λ' H γ η D K₂ := by
  obtain ⟨h,E,hm,he,ht⟩ := h
  refine ⟨pinned_integer_initial hH hpow h,E,hm,he,?_⟩
  intro p U hu
  obtain ⟨Y,hY,hy⟩ := ht p hu
  refine ⟨Y,?_,hy⟩
  intro μ _ hp hq
  exact (hY μ hp hq).mono (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
      (uni_integer_error A K₂ s.pos.le)) hH)

variable {H₁ : ℝ}
theorem rect_scalar_initial_trial (hN : 6 ≤ (⌊A⌋₊:ℝ)) (hH : H₁ ≤ 6*H) (h : 0 ≤ H)
    (hi : d.RectInitial e hσ ρ c X Λ Λ' H₁ γ η D (K₂+1)) :
    d.RectInitial e hσ ρ (c+1) X Λ Λ' H γ η D K₂ := by
  obtain ⟨hi,E,hm,he,ht⟩ := hi
  refine ⟨pinned_scalar_initial_trial hN hH h hi,E,hm,he,?_⟩
  intro p U hu
  obtain ⟨Y,hY,hy⟩ := ht p hu
  refine ⟨Y,?_,hy⟩
  intro μ _ hp hq
  refine (hY μ hp hq).mono ?_
  rw [add_mul,add_mul]
  exact add_le_add (scalar_poly_trial hN hH h _) (scalar_exp_trial hN hH h)

def RectBarePair (d : Board s w N θ M) (e : s.Shot y) (hσ : 0 < σ) (ρ c : ℕ)
    (X : TangentV) (T : Set (ℕ → Ω)) (H η D K₂ : ℝ) :=
  ∃ E : Set (ℕ → Ω), MeasurableSet E ∧ E ⊆ T ∧ (ν₀).real Eᶜ ≤ (ν₀).real Tᶜ ∧
  ∀ (p : PT) {U : ℝ}, 2*D*Real.exp y ≤ U →
    ∃ Y : pairs → ℝ, RectCost P ρ Y
      (((n₀)^c*Real.exp (-(η/2*(U/Real.exp y)))+Real.exp (-K₂*(n₀)))*H) ∧
      ∀ z ∈ E, ∀ z' ∈ E, rawRead W (testing U p.1) z = rawRead W (testing U p.1) z' →
        let L := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
        ‖L z-L z'‖ ≤ Y (z,z')

variable {Δ Δ' Δ'' : Set (ℕ → Ω)}
theorem rect_bare_pair
    (hm : MeasurableSet (d.uniGood Λ Λ' Δ Δ' Δ''))
    (hs : d.uniGood Λ Λ' Δ Δ' Δ'' ⊆ d.room.self_of_nhds.safe (s.grid.firstFace y))
    (h : d.RectInitial e hσ ρ c X Λ Λ' H γ η D K₂) :
    let T := d.uniGood Λ Λ' Δ Δ' Δ''
    d.UniInitial e hσ ρ c X Tᶜ Tᶜ H γ η D K₂ ∧
    d.PinnedBarePair e hσ ρ c X T H η D K₂ ∧
    d.RectBarePair e hσ ρ c X T H η D K₂ := by
  intro T
  obtain ⟨h,E,hE,he,ht⟩ := h
  have hh := pinned_bare_pair hm hs (pinned_good_initial h)
  refine ⟨hh.1,hh.2,T ∩ E,hm.inter hE,Set.inter_subset_left,?_,?_⟩
  · have hl : (T ∩ E)ᶜ ⊆ Tᶜ ∪ Eᶜ := by tauto_set
    refine (measureReal_mono hl).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_of_nonpos_right he
  intro p U hU
  obtain ⟨Y,hY,hy⟩ := ht p (U:=U/2) (by linarith only [hU])
  rw [show η/2*(U/Real.exp y) = η*(U/2/Real.exp y) by ring]
  refine ⟨Y,hY,?_⟩
  intro z hz z' hz' hraw
  have hx : rawRead W (testing (2*(U/2)) p.1) z = rawRead W (testing (2*(U/2)) p.1) z' := by
    rw [show 2*(U/2) = U by ring]
    exact hraw
  exact hy (z,z') hz.2 hz'.2 hx hz.1.1.1.1.1.2 hz'.1.1.1.1.1.2
    hz.1.1.1.1.2 hz'.1.1.1.1.2 (hs hz.1) (hs hz'.1)


end Board
end Gauge
end Critical.Shield.Method.Vary
end