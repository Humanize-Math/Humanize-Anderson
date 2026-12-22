import PaperAlignment.EarlierUniPinnedFirst
import PaperAlignment.EarlierUniScalarEvent
import PaperAlignment.EarlierUniScalarBudget

/-! Preserve pointwise comparisons throughout the bare-operator range and the scalar change of variables. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPinnedBareUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def PinnedStartDifference (d : Board s w N θ M) (e : s.Shot y) {σ : ℝ} (hσ : 0 < σ)
    (ρ : ℕ) (X : TangentV) (Λ Λ' : Set (ℕ → Ω)) (p : PT) (U H : ℝ) :=
  ∃ Y : pairs → ℝ, Bound (twins W (testing U p.1)) ρ Y H ∧
    ∀ᶠ b in Room.pinned W (testing U p.1), b.1 ∉ Λ → b.2 ∉ Λ → b.1 ∉ Λ' → b.2 ∉ Λ' →
      b.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      b.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      let T := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
      ‖T b.1 - T b.2‖ ≤ Y b

theorem pinned_start_far_comparison (hρ : ρ ≠ 0) (p : PT)
    (h : d.UniStartRows e hσ ρ c X H γ) (hR : 0 ≤ R) (hd : R/240 ≤ dist p.1 p.2)
    (hm : A^c*Real.exp (-(γ*(R/240/obsR)))*H ≤ S) :
    d.PinnedStartDifference e hσ ρ X Λ Λ' p U S := by
  let V := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
  let T := (h₀).safe (obs)
  have hc := (rawInfo W (testing U p.1)).le
  have ht := (h₀).safe_meas e.bound
  have hh := (h p (by positivity : 0 ≤ R/240/obsR)
    ((div_mul_cancel₀ _ (Real.exp_pos _).ne').le.trans hd)).indicator ht
  have hv := (hh.norm.lift _ (Twin.first ν₀ hc)).add (hh.norm.lift _ (Twin.second ν₀ hc)) hρ
  refine ⟨_,hv.mono (by linarith only [hm]),?_⟩
  apply Eventually.of_forall
  intro b _ _ _ _ h₁ h₂ T'
  change ‖V b.1 - V b.2‖ ≤ ‖T.indicator V b.1‖ + ‖T.indicator V b.2‖
  rw [Set.indicator_of_mem h₁,Set.indicator_of_mem h₂]
  exact norm_sub_le _ _

theorem pinned_start_close_comparison (p : PT)
    (h : d.PinnedFirstTwins hσ e Λ Λ' p.1 ρ U R δ S)
    (hb : d.BriefBare e hσ Λ n Y₀)
    (hR : 0 ≤ R) (hd : dist p.1 p.2 ≤ R/240)
    (hX : TrialBudget s w (r₀) X (A^6*H))
    (hm : 4*A^6*S*earlierDecayFloor δ ((Room.focusedExponent m-21)*A) (R/obsR)*H ≤ F) :
    d.PinnedStartDifference e hσ ρ X Λ Λ' p U F := by
  let V := forward (r₀) w.2.1.2.1 X
  let T := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
  let Z := earlierDecayFloor δ ((Room.focusedExponent m-21)*A) (R/obsR)
  have hZ : 0 ≤ Z := (Real.exp_pos _).le
  obtain ⟨Y,hY,hy⟩ := h
  have hh := (hY.scale (shortSize s V)).scale Z
  rw [Real.norm_of_nonneg (shortSize_nn s V),Real.norm_of_nonneg hZ] at hh
  refine ⟨_,hh.mono ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX.short hY.pos) hZ).trans
      ((le_of_eq (by unfold Z; ring)).trans hm)
  have ht : ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (obs) → T z = d.lensFirstEntry e hσ V p z := by
    filter_upwards [hb.2 X] with z hz h₁
    unfold T shortRowEntry
    rw [d.runningRow_block]
    change Reading.shortReport (obsA).positive hσ (d.pointRow e (Nat.zero_le _) X z) p = _
    rw [((hz h₁).2 p).2 0 (Nat.zero_le _),Finset.Ico_self,Finset.sum_empty,add_zero]
    rfl
  filter_upwards [hy V,pin_left W (testing U p.1) ht,
    pin_right W (testing U p.1) ht] with b hf h₁ h₂ h₃ h₄ h₅ h₆ hz hz' T'
  change ‖T b.1 - T b.2‖ ≤ _
  rw [h₁ hz,h₂ hz',norm_sub_rev]
  exact (hf h₃ h₄ h₅ h₆ hz hz' p (by rw [dist_self];positivity) hd).trans_eq
    (by simp only [smul_eq_mul];unfold Z;ring)

def PinnedStartAt (d : Board s w N θ M) (e : s.Shot y) {σ : ℝ} (hσ : 0 < σ)
    (ρ c : ℕ) (X : TangentV) (Λ Λ' : Set (ℕ → Ω)) (H γ η D K₂ : ℝ) :=
  d.UniStartRows e hσ ρ c X H γ ∧
  ∀ (p : PT) {U : ℝ}, D*Real.exp y ≤ U →
    d.PinnedStartDifference e hσ ρ X Λ Λ' p U
      ((A^c*Real.exp (-(η*(U/Real.exp y)))+Real.exp (-K₂*A))*H)

theorem pinned_start_scaled (hρ : ρ ≠ 0)
    (hX : TrialBudget s w (r₀) X (A^6*H))
    (hb : d.BriefBare e hσ Λ n Y₀)
    (hD : 1 ≤ D) (hδ : 0 < δ) (hg : 0 < γ)
    (hS : 4*A^6*S ≤ A^c)
    (hn : (Room.focusedExponent m - 21)/uniFirstExponent n δ γ ≤ A)
    (hrem : ∀ ξ v : ℝ, A^c*earlierDecayFloor ξ ((Room.focusedExponent m-21)*A) v ≤
        A^c*Real.exp (-(ξ*v))+Real.exp (-K₂*A))
    (h₁ : ∀ (x : UnitTorus) {U : ℝ}, D*Real.exp y ≤ U →
      d.PinnedFirstTwins hσ e Λ Λ' x ρ U (uniFirstRadius A y U n) δ S)
    (h₂ : d.UniStartRows e hσ ρ c X H γ) :
    d.PinnedStartAt e hσ ρ c X Λ Λ' H γ (uniFirstExponent n δ γ) D K₂ := by
  refine ⟨h₂,?_⟩
  intro p U hU
  have ha := s.pos
  have hH := nonneg_of_mul_nonneg_right hX.nn (pow_pos ha _)
  let κ := uniFirstExponent n δ γ
  let R := uniFirstRadius A y U n
  have hU₀ := (mul_nonneg (zero_le_one.trans hD) (Real.exp_pos _).le).trans hU
  obtain ⟨hR,hnear,hfar⟩ := uni_first_radius (n:=n) (y:=y) hU₀
    (by linarith only [s.large] : 1 ≤ A) hδ hg hn
  rcases le_total (dist p.1 p.2) (R/240) with h | h
  · exact pinned_start_close_comparison p (h₁ p.1 hU) hb hR h hX (mul_le_mul_of_nonneg_right
      ((mul_le_mul hS hnear (Real.exp_pos _).le (by positivity)).trans (hrem κ _)) hH)
  exact pinned_start_far_comparison hρ p h₂ hR h (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ A^c)).trans (hrem κ _)) hH)

theorem SensorSetup.pinned_initial_payment {u : ℝ} (g : SensorSetup W φ m B K u)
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
            d.PinnedStartAt e hσ ρ c X Λ Λ' H γ η D₀ K₂ := by
  obtain ⟨D,G,L,α,hD,hG,hL,hα,hr⟩ := g.pinned_rate_physical hB family hT hh hδ hβ
  filter_upwards [hr] with R hr
  filter_upwards [hr] with J hr n f σ hσ uσ
  obtain ⟨a⟩ := short_initial_lenses q hσ uσ
  obtain ⟨r,hfar⟩ := uni_start_prepared (uσ.trans (by norm_num)) W φ m hB family.profiles a
  obtain ⟨D₀,J₀,F,δ,l,hD₀,hJ₀,hF,hd,hnear⟩ :=
    pinned_first_prepared hσ uσ W φ m hB family n hD hG hL hα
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
  exact pinned_start_scaled hρ hX hbare hD₁ hd hg hS (hn.trans d.fit.low) (hrem A d.fit.low)
    (hnear d hreg hx f hk y e hl hu hshort hb (hw hk hl hu e)) hs

local notation "n₀" => (⌊A⌋₊:ℝ)
def PinnedInitial (d : Board s w N θ M) (e : s.Shot y) {σ : ℝ} (hσ : 0 < σ)
    (ρ c : ℕ) (X : TangentV) (Λ Λ' : Set (ℕ → Ω)) (H γ η D K₂ : ℝ) :=
  (∀ (p : PT) {u : ℝ}, 0 ≤ u → u*Real.exp y ≤ dist p.1 p.2 →
    Bound ((ν₀).restrict (d.room.self_of_nhds.safe (s.grid.firstFace y))) ρ
      (d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p)
      ((n₀)^c*Real.exp (-(γ*u))*H)) ∧
  ∀ (p : PT) {U : ℝ}, D*Real.exp y ≤ U →
    d.PinnedStartDifference e hσ ρ X Λ Λ' p U
      (((n₀)^c*Real.exp (-(η*(U/Real.exp y)))+Real.exp (-K₂*(n₀)))*H)

theorem pinned_integer_initial (hH : 0 ≤ H) (hpow : A^j ≤ (n₀)^c)
    (h : d.PinnedStartAt e hσ ρ j X Λ Λ' H γ η D (max 0 K₂)) :
    d.PinnedInitial e hσ ρ c X Λ Λ' H γ η D K₂ := by
  constructor
  · intro p u hu hd
    refine (h.1 p hu hd).mono ?_
    have ha := s.pos
    exact (half_le_self (by positivity)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hH)
  intro p U hU
  obtain ⟨Y,hY,hy⟩ := h.2 p hU
  exact ⟨Y,hY.mono (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
      (uni_integer_error A K₂ s.pos.le)) hH),hy⟩

variable {H₁ : ℝ}
theorem pinned_scalar_initial_trial (hN : 6 ≤ (⌊A⌋₊:ℝ)) (hH : H₁ ≤ 6*H) (h : 0 ≤ H)
    (hi : d.PinnedInitial e hσ ρ c X Λ Λ' H₁ γ η D (K₂+1)) :
    d.PinnedInitial e hσ ρ (c+1) X Λ Λ' H γ η D K₂ := by
  refine ⟨fun p {_} hu hd => (hi.1 p hu hd).mono (scalar_poly_trial hN hH h _),?_⟩
  intro p U hu
  obtain ⟨Y,hY,hd⟩ := hi.2 p hu
  refine ⟨Y,hY.mono ?_,hd⟩
  rw [add_mul,add_mul]
  exact add_le_add (scalar_poly_trial hN hH h _) (scalar_exp_trial hN hH h)



variable {Δ Δ' Δ'' : Set (ℕ → Ω)}
theorem pinned_good_initial (h : d.PinnedInitial e hσ ρ c X Λ Λ' H γ η D K₂) :
    let E := (d.uniGood Λ Λ' Δ Δ' Δ'')ᶜ
    d.PinnedInitial e hσ ρ c X E E H γ η D K₂ := by
  intro E
  refine ⟨h.1,?_⟩
  intro p U hu
  obtain ⟨Y,hY,hw⟩ := h.2 p hu
  refine ⟨Y,hY,?_⟩
  filter_upwards [hw] with z hz h₁ h₂ _ _
  have hx : z.1 ∈ d.uniGood Λ Λ' Δ Δ' Δ'' := not_not.mp h₁
  have hy : z.2 ∈ d.uniGood Λ Λ' Δ Δ' Δ'' := not_not.mp h₂
  exact hz hx.1.1.1.1.2 hy.1.1.1.1.2 hx.1.1.1.2 hy.1.1.1.2

end Board
end Gauge
end Critical.Shield.Method.Vary
end