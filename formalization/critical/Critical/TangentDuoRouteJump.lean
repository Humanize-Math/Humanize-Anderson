import Critical.TangentDuoResult
import Critical.AnnulusFrozenIdle
import Critical.AnnulusFrozenTrade
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoRouteJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem contact_for_post {c e : Contact (ℕ → Ω) β}
    (hs : c.s = e.s) (hb : c.b = e.b) (ha : c.a = e.a) : c = e := by
  cases c
  cases e
  simp only at hs hb ha
  subst_vars
  rfl

theorem jump_to_frozen (hd : DecisionJets W φ m B)
    (hsig : d.DecisionSignals) (hj : j < (endIndex)) (hr : Regime C N θ)
    (X : TangentV) (x : PT) :
    eLpNorm (d.transferJump hj X x) 128 (d.pointLaw (j+1)) =
      eLpNorm (d.frozenJump hj X x) 128 (d.frozenPointLaw (j+1)) := by
  have hh : level s N θ (j+1) ≤ s.grid.k := (s.scheduled d.fit d.small hj).bound
  have ha : d.frozenPointLaw (j+1) = d.pointLaw (j+1) := by
    rw [frozenPointLaw,pointLaw,hsig.safe hh]
  have hi := d.level_open (show j+1 ≤ (endIndex) from hj)
  have he : d.site (j:=j+1) hj = d.frozenSite (j:=j+1) hj :=
    contact_for_post rfl (congrArg (restrictSample (restore_measurable W))
      ((hd (h₀) le_rfl).1 _ hi)) rfl
  have hforce : ∀ i, ∀ hi : i ≤ (endIndex),
      d.force hi hj X =ᵐ[d.pointLaw i] d.frozenForce hj X (level s N θ i) := by
    intro i hi
    have hh : level s N θ i ≤ s.grid.k := (s.scheduled d.fit d.small hi).bound
    filter_upwards [d.force_eq hi hj X] with z hz
    rw [hz,frozenForce,hsig.state hh]
  have ht : d.pointLaw (j+1) ≤ d.pointLaw j :=
    Measure.restrict_mono (Shot.later_safe (h₀) (d.level_le hj (Nat.le_succ j) hr)) le_rfl
  rw [ha]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hforce _ hj,ae_mono ht (hforce _ hj.le)] with z h₁ h₂
  rw [transferJump,frozenJump,he,h₁,h₂]

theorem flat_transfer (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    let L := max (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q h K)) (by norm_num : (0:ℝ) ≤ 26))).choose
      ((4*(max 0 (sensor_exponent q h)+56)+4)/
        (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K).choose_spec.choose)
    ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    OffBall.Clipping W φ (64*(plateDepth (frozenExponent q h K)).val) B →
    TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r D f n : ℕ), 1 ≤ f → ∀ θ M : ℝ, 
      f+2+2*(4*n)+3 ≤ D → pdepth θ (f+2+2*(4*n)) ≤ r →
      ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      d.SafeCost → d.Certified → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {C : ℝ}, Regime C N θ →
      ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H →
      ∀ {j} (hj : j < Tangent.Radii.count N A θ),
        ∀ {E : Set (ℕ → Ω)} {u : ℝ}, 24 ≤ u → d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K+1) E →
        (∀ {u} (h : s.Room u), h.AgreesAt (level s N θ (j+1))) →
        d.Relaxed hj X r D f n u H χ E →
        ∀ y : PT, eLpNorm (d.frozenJump hj X y) 128 (d.frozenPointLaw (j+1)) ≤
          ENNReal.ofReal (reserve N H) := by
  intro L m hm hw hloc family h₄ hT hh hδ hβ hg
  have hp₀ := given_plate W φ q hB h hb K hm ((max_le_iff.mp hw).2)
    hloc family (ζ₀:=plateDepth (frozenExponent q h K)) h₄ hT hh hδ hβ hg
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually hp₀] with R h₉
  filter_upwards [h₉] with J h₁₀
  intro χ hχ r D f n hf θ M hD hr
  let v := Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))
  obtain ⟨T,hT'⟩ := eventually_atTop.mp <| (wide_margin θ D v).and
    (h₁₀ (half_pos (offset_pos hχ)))
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (flat_frozen_opening W φ m hB family.profiles
    (f+2+2*(4*n)) θ M)
  filter_upwards [flat_current W φ q hB h hb K hm ((max_le_iff.mp hw).1)
      hloc family hχ (overhead θ D + (r+13)) f n hf,eventually_ge_atTop T,
    eventually_ge_atTop T₀, retention W φ m B hh,
    frozen_response_jump W φ m B family.profiles (frozenExponent q h K),
    frozen_high_explicit W φ m B hb hloc (by decide : 0 < 128), count_length θ,
    eventually_ge_atTop |M|, eventually_ge_atTop (2*φ.radius), eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency] with N hstage hL' h₀T hret hpay high hlen hM hφ hm' hd
  intro A s w d hP hS hs hcert hw' C h' X H hflat j hj E u hu hrep heq hst x
  have hl : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hX := hflat.velocity
  by_cases hx : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · have hz := high d hl hw' X (Y:=0) (by rw [hx,norm_zero,mul_zero])
      (fun he => (he hx).elim)
    rw [d.inactive_jump hj hz]
    exact bot_le
  obtain ⟨hp,hq'⟩ := hT' A (hL'.trans d.fit.low)
  obtain ⟨F,hF,hF',hs₀,he₀⟩ := hq' d.room (s.scheduled d.fit d.small hj).bound
    hP (d.before_level hj) heq (d.through_level hj hS)
  obtain ⟨hstamp,hsen⟩ := d.join_plate hj hrep hF hF' hs₀ (he₀ _ (coord_le _))
  have hn : ((j+1:ℕ):ℝ) ≤ A := (Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count N A θ from hj)).trans
    (hlen d.fit)
  have hc : ∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi :=
    fun i _ hi => hcert i hi
  have hr' := d.relaxed_relay (hret d hl hw') hs hj hP hn hc (hM.trans d.fit.low)
    hu hX hp (fun a _ hk => hflat.all _ a (hk.trans hj.le))
    hstamp.measurable hs₀ hχ h' (hφ.trans d.fit.low) (hm'.trans d.fit.low)
    (hd.trans d.fit.low) hD hr hsen (Relaxed.enlarge d hst subset_union_left) hx
  have high' := high d hl hw' X hX (fun hy => (balancing_norm s.pos.le hy).trans hX)
  rw [hm] at high'
  refine (hpay d h' hj high' ?_ x).trans
    (ENNReal.ofReal_le_ofReal (jumpLimit_le d.fit.positive.le hflat.nonneg))
  exact hstage d hP hw' hflat hj hstamp (by
    intro l hl
    rcases le_or_gt (s.grid.t (l+1)) (A^(f+2+2*(4*n))*s.grid.t 0) with hv|hv
    · exact Or.inl ⟨hv,hT₀ A (h₀T.trans d.fit.low) d hP hj hl hv hs hc h' hw' hflat⟩
    exact Or.inr ⟨hv.le,hr' l hl hv⟩)


open Cubic.Feed (duoScale)
open Tangent.Origin

theorem SensorSetup.flat_jump {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ →
    ∀ᶠ N in atTop, ∀ {A C σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := duoScale N σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.rolling A x) P (-A/100) (2*R) →
      ∀ i, ∀ hi : i < Tangent.Radii.count N A θ, ∀ y : PT,
        eLpNorm (d.transferJump hi X y) 128 (d.pointLaw (i+1)) ≤
          ENNReal.ofReal (reserve N H) := by
  have hp := flat_transfer W φ q hB m.H zero_lt_one K (m:=m)
    rfl h.width h.localized family h.spatial hT hh hδ hβ hg
  have hs := h.testable hB family hT hh hδ hβ hg hsc
  have hv := h.flat_views hcover hB family hnorm hT hh hδ hβ hg hd
  filter_upwards [hp,hs,hv] with R hp hs hv
  filter_upwards [hp,hs,hv,eventually_ge_atTop (0:ℝ)] with J hp hs hv hJ
  intro θ M hθ
  obtain ⟨χ,r,D,f,n,hχ,hf,hD,hr,hv⟩ := hv θ M hθ
  filter_upwards [hp hχ r D f n hf θ M hD hr, hs, hv, eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hp₀ hs hv hN h₂
  intro A C σ x s d hsig hline hP hr hg hq b t v L hσ hm hL hl e X H hD hS
  have hL₀ : -(-A,x,(0:State)).1 ≤ 2*A := by dsimp;linarith only [s.pos]
  have hS' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  obtain ⟨hs,hc,_⟩ := hs d hP hL₀ hS' hq
  have hw : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  obtain ⟨hH,hv',hx⟩ := d.compensate_arc hσ hm hL hl hJ h₂
  have hX : d.FlatScale X H := d.flat_velocity hg (hσ.le.trans hH) (hv'.trans
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [s.pos])) hH hσ.le
      (Real.exp_pos _).le)) hx hD
  have hrel := hv d hsig hline hs hc hP hS' hw hr hX
  intro i hi y
  obtain ⟨E,hrep,hy⟩ := hrel i hi
  rw [d.jump_to_frozen hd hsig hi hr]
  exact hp₀ d hP hS' hs hc hw hr hX hi (by linarith only [h.large,historyExponent_nonneg m] :
    24 ≤ u) hrep (fun h => (hd h (s.scheduled d.fit d.small hi).bound).1) hy y

end Board
end Gauge
end Critical.Shield.Method.Vary

