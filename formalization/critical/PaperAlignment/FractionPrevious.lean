import Critical.SpatialWindowCurrent
import Critical.SpatialWindowPrevious
import PaperAlignment.FractionRestart

/-! Fixed-fraction version of SpatialWindowCurrent and SpatialWindowPrevious.
The full-trajectory center condition is replaced by safety through exp(-A/100). -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_spatialWindowCurrentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)

/-- The order of quantifiers permits choosing the spatial multiplier
before constructing a method. In particular it need not depend on the
response estimates for the resulting process. -/

theorem fraction_current_relay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    let L := (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q h K)) (by norm_num : (0:ℝ) ≤ 26))).choose
    ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    OffBall.Clipping W φ 64 B → OffBall.Clipping W φ ((crudePrice m+2)+10) B →
    OffBall.Clipping W φ (crudePrice m+2) (B/2) → TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r f n : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, s.FractionSafe w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)} {u : ℝ}, d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K) E →
        d.FrozenRelay hj X (r+Even.offsetDegree χ A) f n u H E →
        ∀ l ∈ between s N θ j, d.FrozenPrice hj X l H (frozenExponent q h K) := by
  intro L m hm hw hloc family h₁ h₂ h₃ hT hh hδ hβ hg
  filter_upwards [fraction_calibrated_all W φ m hB family h₁ h₂ h₃ hT hh hδ hβ hg] with R h₆
  filter_upwards [h₆] with J h₈
  intro χ hχ r f n hf θ M
  obtain ⟨T,hT'⟩ := eventually_atTop.mp (frozen_opening W φ m hB family.profiles
    (f+2+2*(4*n)) θ M)
  filter_upwards [h₈,flexible_current W φ q hB h hb K hm hw hloc family hχ r f n hf,eventually_ge_atTop T,
    Shot.fraction_calibration W φ m J R hβ h₃] with N hcal hstage hL hsafe
  intro hv A s w d u₀ hA hB' hN' hP hS C a b h hg' hq ha hb z p x X j hj H E u hrep hst
  have hs : d.SafeCost := fun _ hi => hsafe hv hA hB' hN' d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  refine hstage d hP h hg' hq ha hb x hj hrep ?_
  intro l hl
  rcases le_or_gt (s.grid.t (l+1)) (A^(f+2+2*(4*n))*s.grid.t 0) with hu|hu
  · exact Or.inl ⟨hu,hT' A (hL.trans d.fit.low) d hP hj hl hu hs
      (fun _ _ hi => hcal hv d hA hB' hN' hP hS hq hi) h hg' hq ha hb x⟩
  exact Or.inr ⟨hu.le,hst l hl hu⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_spatialWindowPreviousFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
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
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)

open Alarm.OffBall Room

theorem fraction_relaxed_previous_at (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    let L := max (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q h K)) (by norm_num : (0:ℝ) ≤ 26))).choose
      ((4*(max 0 (sensor_exponent q h)+56)+4)/
        (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K).choose_spec.choose)
    ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    OffBall.Clipping W φ 64 B → OffBall.Clipping W φ ((crudePrice m+2)+10) B →
    OffBall.Clipping W φ (crudePrice m+2) (B/2) →
    OffBall.Clipping W φ (64*(plateDepth (frozenExponent q h K)).val) B →
    TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r D f n p₀ : ℕ), 1 ≤ f → ∀ θ M : ℝ, ∀ {δ : ℝ}, 0 < δ →
      f+2+2*(4*n)+3 ≤ D → pdepth θ (f+2+2*(4*n)) ≤ r →
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, s.FractionSafe w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)} {u : ℝ}, 24 ≤ u → d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K+1) E →
        (∀ {u} (h : s.Room u), h.AgreesAt (level s N θ (j+1))) →
        d.Relaxed hj X r D f n u H χ E →
        ∀ l ∈ between s N θ j, ∀ i, ∀ hi : i ≤ j+1, j ≤ i+p₀ →
          Guard (d.frozenPointLaw (j+1)) (d.room.self_of_nhds.frozen_touch l)
            (d.frozenSensor (hi.trans hj) X l) (Real.exp (δ*A)*H) := by
  intro L m hm hw hloc family h₁ h₂ h₃ h₄ hT hh hδ hβ hg
  have h₀' := fraction_current_relay W φ q hB h hb K hm ((max_le_iff.mp hw).1)
    hloc family h₁ h₂ h₃ hT hh hδ hβ hg
  have hp₀ := given_plate W φ q hB h hb K hm ((max_le_iff.mp hw).2)
    hloc family (ζ₀:=plateDepth (frozenExponent q h K)) h₄ hT hh hδ hβ hg
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [h₀',fraction_calibrated_all W φ m hB family h₁ h₂ h₃ hT hh hδ hβ hg,
    ht.eventually hp₀] with R h₅ h₆ h₉
  filter_upwards [h₅,h₆,h₉] with J h₇ h₈ h₁₀
  intro χ hχ r D f n p₀ hf θ M δ hδ₀ hD hr
  let v := Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))
  obtain ⟨T,hT'⟩ := eventually_atTop.mp <| (wide_margin θ D v).and
    (h₁₀ (half_pos (offset_pos hχ)))
  have hr₀ : 0 < stripRate δ := by unfold stripRate; positivity
  obtain ⟨T',hT₁⟩ := eventually_atTop.mp <| (h₁₀ (half_pos (offset_pos hr₀))).and
    ((eventual_price (p₀+4) 15).and ((shift_budget p₀ (p₀+4) hδ₀).and
      ((Gauge.account W φ m B).and ((Real.tendsto_exp_atTop.eventually
        (eventually_ge_atTop (sensorCost q K))).and power_small))))
  filter_upwards [h₈,h₇ hχ (overhead θ D + (r+13)) f n hf θ M,eventually_ge_atTop T,
    Shot.fraction_calibration W φ m J R hβ h₃, retention W φ m B hh,
    frozen_high_explicit W φ m B hb hloc (by decide : 0 < 128), count_length θ,
    eventually_ge_atTop |M|, eventually_ge_atTop (2*φ.radius), eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop T',eventually_ge_atTop (8/δ:ℝ)] with N hcal hstage hL' hsafe hret high hlen hM hφ hm' hd hT₀ hA₀
  intro hv A s w d u₀ hA hB' hN' hP hS C a b' h' hg' hq ha hb' z p x X j hj H E u hu hrep heq hst l hl₀ i hi hi'
  have hs : d.SafeCost := fun _ hi => hsafe hv hA hB' hN' d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  have hl : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hw' : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds h' hg' hq ha hb' d.fit.low).2.2
  have hX : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (13*A)*H := d.trial_request h' hg' hq ha hb' x hj.le
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hL₀ := (Finset.mem_Ico.mp hl₀).2
  obtain ⟨ht₀,hp₀,hb₀,haccount,hK₀,hcost⟩ := hT₁ A (hT₀.trans d.fit.low)
  obtain ⟨G,hG,hG',hs₁,he₁⟩ := ht₀ d.room (s.scheduled d.fit d.small hj).bound
    hP (d.before_level hj) heq (d.through_level hj hS)
  by_cases hx : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · have hz := high d hl hw' X (Y:=0) (by rw [hx,norm_zero,mul_zero])
      (fun he => (he hx).elim)
    exact d.old_zero hj hi hL₀ hz hs₁ hK₀ (haccount s) hH
  obtain ⟨hp,hq'⟩ := hT' A (hL'.trans d.fit.low)
  obtain ⟨F,hF,hF',hs₀,he₀⟩ := hq' d.room (s.scheduled d.fit d.small hj).bound
    hP (d.before_level hj) heq (d.through_level hj hS)
  obtain ⟨hstamp,hsen⟩ := d.join_plate hj hrep hF hF' hs₀ (he₀ _ (coord_le _))
  have hn : ((j+1:ℕ):ℝ) ≤ A := (Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count N A θ from hj)).trans
    (hlen d.fit)
  have hc : ∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi :=
    fun _ _ hi => hcal hv d hA hB' hN' hP hS hq hi
  have hr' := d.relaxed_relay (hret d hl hw') hs hj hP hn hc (hM.trans d.fit.low)
    hu hX hp (fun _ hi hk => d.nearby_charge h' hg' hq x X hj.le hi hk)
    hstamp.measurable hs₀ hχ h' (hφ.trans d.fit.low) (hm'.trans d.fit.low)
    (hd.trans d.fit.low) hD hr hsen (Relaxed.enlarge d hst subset_union_left) hx
  have hcur := hstage hv d hA hB' hN' hP hS h' hg' hq ha hb' x hj hstamp hr' l hl₀
  obtain ⟨hfee,hu'⟩ := d.old_plate hj hG' hs₁ (he₁ _ (coord_le _))
  have hs₀' := (balancing_norm s.pos.le hx).trans hX
  have hold := d.old_step (hret d hl hw') hs hj hP hn hc (hM.trans d.fit.low)
    hH hX hs₀' hp₀ hb₀ (fun _ hi hk => d.nearby_charge h' hg' hq x X hj.le hi hk)
    hG hs₁ h' (hφ.trans d.fit.low) (hm'.trans d.fit.low)
    (hd.trans d.fit.low) hu' hl₀ hi hi'
  have hhi := high d hl hw' X hX (fun _ => hs₀')
  rw [hm] at hhi
  exact d.lagged_control_at (δ:=δ) hj hi hL₀ hhi hs₁ hK₀ (haccount s) hcost
    (by linarith only [(div_le_iff₀ hδ₀).mp (hA₀.trans d.fit.low)]) hcur hG hfee hold

theorem fraction_relaxed_previous (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    let L := max (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q h K)) (by norm_num : (0:ℝ) ≤ 26))).choose
      ((4*(max 0 (sensor_exponent q h)+56)+4)/
        (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K).choose_spec.choose)
    ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    OffBall.Clipping W φ 64 B → OffBall.Clipping W φ ((crudePrice m+2)+10) B →
    OffBall.Clipping W φ (crudePrice m+2) (B/2) →
    OffBall.Clipping W φ (64*(plateDepth (frozenExponent q h K)).val) B →
    TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r D f n p₀ : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      f+2+2*(4*n)+3 ≤ D → pdepth θ (f+2+2*(4*n)) ≤ r →
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, s.FractionSafe w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)} {u : ℝ}, 24 ≤ u → d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K+1) E →
        (∀ {u} (h : s.Room u), h.AgreesAt (level s N θ (j+1))) →
        d.Relaxed hj X r D f n u H χ E →
        ∀ l ∈ between s N θ j, ∀ i, ∀ hi : i ≤ j+1, j ≤ i+p₀ →
          Guard (d.frozenPointLaw (j+1)) (d.room.self_of_nhds.frozen_touch l)
            (d.frozenSensor (hi.trans hj) X l) (Real.exp (A/32000)*H) := by
  intro L m hm hw hloc family h₁ h₂ h₃ h₄ hT hh hδ hβ hg
  filter_upwards [fraction_relaxed_previous_at W φ q hB h hb K hm hw hloc family h₁ h₂ h₃ h₄ hT hh hδ hβ hg]
    with R hR
  filter_upwards [hR] with J hJ
  intro χ hχ r D f n p₀ hf θ M hD hr
  filter_upwards [hJ hχ r D f n p₀ hf θ M (by norm_num : (0:ℝ) < 1/32000) hD hr] with N hN
  intro hv A s w d u₀ hA hB' hN' hP hS C a b' h' hg' hq ha hb' z p x X j hj H E u hu hrep heq hst l hl₀ i hi hi'
  rw [show A/32000=1/32000*A by ring]
  exact hN hv d hA hB' hN' hP hS h' hg' hq ha hb' x hj hu hrep heq hst l hl₀ i hi hi'

end Board
end Gauge
end Critical.Shield.Method.Vary
end
