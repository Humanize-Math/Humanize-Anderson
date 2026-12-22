import Critical.AnnulusFrozenReceipt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenCallbackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Alarm.OffBall

theorem callback_from (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ)
    {L : ℝ} (hL : ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    OffBall.Clipping W φ 64 B → OffBall.Clipping W φ ((crudePrice m+2)+10) B →
    OffBall.Clipping W φ (crudePrice m+2) (B/2) → TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r f n : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, ActiveCenter W φ m B J R N u₀ w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)} {u : ℝ}, d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K) E →
        d.FrozenRelay hj X r f n u H E →
        ∀ y : PT, eLpNorm (d.frozenJump hj X y) 128 (d.frozenPointLaw (j+1)) ≤
          ENNReal.ofReal (jumpLimit N H)) :
    ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    OffBall.Clipping W φ 64 B → OffBall.Clipping W φ ((crudePrice m+2)+10) B →
    OffBall.Clipping W φ (crudePrice m+2) (B/2) → TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r D f n : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, ActiveCenter W φ m B J R N u₀ w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)} {u : ℝ}, 24 ≤ u → d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K) E →
        d.Callback hj X r D f n u H E →
        ∀ y : PT, eLpNorm (d.frozenJump hj X y) 128 (d.frozenPointLaw (j+1)) ≤
          ENNReal.ofReal (jumpLimit N H) := by
  intro m hm hw hloc family h₁ h₂ h₃ hT hh hδ hβ hg
  have h₀' := hL hm hw hloc family h₁ h₂ h₃ hT hh hδ hβ hg
  filter_upwards [h₀',calibrated_all W φ m hB family h₁ h₂ h₃ hT hh hδ hβ hg] with R h₅ h₆
  filter_upwards [h₅,h₆] with J h₇ h₈
  intro χ hχ r D f n hf θ M
  let v := Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))
  obtain ⟨T,hT'⟩ := eventually_atTop.mp <| (eventual_margin θ D v).and
    (Method.meshes hloc q.setup)
  filter_upwards [h₈,h₇ hχ (overhead θ D + (r+13)) f n hf θ M,eventually_ge_atTop T,
    Shot.calibration_safe W φ m J R hβ h₃, retention W φ m B hh,
    frozen_high_explicit W φ m B hb hloc (by decide : 0 < 128), count_length θ,
    eventually_ge_atTop |M|] with N hcal hstage hL' hsafe hret high hlen hM
  intro hv A s w d u₀ hA hB' hN' hP hS C a b' h' hg' hq ha hb' z p x X j hj H E u hu hrep hst y
  have hs : d.SafeCost := fun _ hi => hsafe hv hA hB' hN' d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  have hl : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hw' : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds h' hg' hq ha hb' d.fit.low).2.2
  have hX : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (13*A)*H := d.trial_request h' hg' hq ha hb' x hj.le
  by_cases hx : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · have hz := high d hl hw' X (Y:=0) (by rw [hx,norm_zero,mul_zero])
      (fun he => (he hx).elim)
    rw [d.inactive_jump hj hz]
    exact bot_le
  obtain ⟨hp,hm'⟩ := hT' A (hL'.trans d.fit.low)
  have ht : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm' s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hn : ((j+1:ℕ):ℝ) ≤ A := (Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count N A θ from hj)).trans
    (hlen d.fit)
  have hc : ∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi :=
    fun _ _ hi => hcal hv d hA hB' hN' hP hS hq hi
  have hr := d.callback_relay (hret d hl hw') hs hj hP hn hc (hM.trans d.fit.low)
    hu hX hp (fun _ hi hk => d.nearby_charge h' hg' hq x X hj.le hi hk) hrep.measurable ht hst hx
  exact hstage hv d hA hB' hN' hP hS h' hg' hq ha hb' x hj hrep hr y

theorem callback_wide (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    OffBall.Clipping W φ 64 B → OffBall.Clipping W φ ((crudePrice m+2)+10) B →
    OffBall.Clipping W φ (crudePrice m+2) (B/2) → TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r D f n : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, ActiveCenter W φ m B J R N u₀ w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)} {u : ℝ}, 24 ≤ u → d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K) E →
        d.Callback hj X r D f n u H E →
        ∀ y : PT, eLpNorm (d.frozenJump hj X y) 128 (d.frozenPointLaw (j+1)) ≤
          ENNReal.ofReal (jumpLimit N H) := by
  obtain ⟨L,hL⟩ := frozen_relay_wide W φ q hB h hb K
  exact ⟨L,callback_from W φ q hB h hb K hL⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
