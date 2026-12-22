import PaperAlignment.EarlierUniPinnedEvent
import PaperAlignment.EarlierUniRectPairs
import PaperAlignment.EarlierUniJunction
import PaperAlignment.EarlierUniScalarFinal

/-! Carry the pointwise restart estimates through calibration and the change to real scalar input coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectPhysicalUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm.Selection Alarm.OffBall
/-- Both estimates hold for the same calibrated method, initial derivatives,
measurement norms and mesh. The exponent in the polynomial estimate is
selected before the requested accuracy of the initial data. -/
theorem T_init_rect {ρ : ℕ} (hρ : ρ ≠ 0) (K₂ : ℝ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup)
        (K : ℝ) (a : EarlierDrift) (δ₀ : ℝ) (c : ℕ → ℝ), 0 < δ₀ ∧ (∀ n, 0 ≤ c n) ∧ q.δ ≤ β ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ C in atTop, ∀ᶠ Λ₁ in atTop, ∃ n n₀ l : ℕ, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
      ∀ {M : ℝ}, 0 < M → ∀ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n)
      Z < (f:ℝ) ∧ ∀ {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100), ∃ (g : BriefRule q hσ) (b₀ g₁ : EarlierDrift) (δ χ B₀ D₅ : ℝ),
        0 < δ ∧ 0 < χ ∧ 0 ≤ B₀ ∧ 1 ≤ D₅ ∧
        ∃ (j : ℕ) (D₀ γ η : ℝ), 1 ≤ D₀ ∧ 0 < γ ∧ 0 < η ∧
        ∃ cP : ℕ, ∀ ε > 0, ∀ᶠ A in atTop, UniPolynomial g b₀ a g₁ uσ (c n) B₀ A f j cP ∧
        ∃ s : Gauge W φ m B A,
          ∀ {x₀ : State}, Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.UniInit C Λ₁ ε ∧
          (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+2+60)*A)) ∧
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∃ (Λ Λ' : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ),
          MeasurableSet Λ ∧ (ν₀).real Λ ≤ 2*Real.exp (-H*A) ∧
          MeasurableSet Λ' ∧ (ν₀).real Λ' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          Bound ν₀ ρ Y (bareCost q A ((f+2)*2+4) (((f+2)*2+4)*l)) ∧
          (∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ) (e : s.Shot y),
           Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
           Real.exp y ≤ (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 →
           d.BriefBare e hσ Λ n₀ Y ∧
           ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
             let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
             let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
             d.PinnedInitial e hσ ρ cP X Λ Λ' H γ η D₀ K₂) ∧
          ∃ D D' D'' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          MeasurableSet D'' ∧ (ν₀).real D'' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          s.Shot y ∧ ∀ e : s.Shot y, ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
            ∃ err : (ℕ → Ω) → ℝ,
              Bound ν₀ ρ err (Real.exp (-K₂*N)*H) ∧
              (∀ (b : UnitTorus) (U : ℝ), Bound (twins W (testing U b)) ρ
                (fun v => err v.1 + err v.2) (Real.exp (-K₂*N)*H)) ∧
              d.UniClipCommon hk e X uσ g a n cP Z δ₀ (c n) D D' err ∧
              d.PinnedClipTwins hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅
                D D' D'' err ∧
              d.RectClipTwins hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅
                D D' D'' err := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num),uni_history_capacity (max 0 K₂+2)] with β p hcapacity
  obtain ⟨H₁,hH₁,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hc' : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H₁ (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH₁)
  filter_upwards [Gauge.exists_large (β:=β) W φ,p.sensorSetup φ W,rect_clip_physical_restarts hρ (max 0 K₂+2) W φ p.tiny hH,
    sample_history W φ p.tiny hH,hc',p.restart_cover φ W hT,
    eventually_gt_atTop (0:ℝ)] with B hg hs hp hhistory hhalf hcover hb
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  obtain ⟨i,⟨hc,hsrc,_⟩,hcov⟩ := ((Trajectory.Chart.calibrated_heat φ W p hT hprice hb l).and (hcover l)).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B l i
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hδ : q.δ ≤ β := hc.gap.le
  obtain ⟨family⟩ := hc.family
  have hM := hg q m hc.step
  have hs₀ := Gauge.strong_safe family hh hb (hsrc.clipping hhalf) hδ p.tiny hT hM hc.screens
  have hinit := Gauge.initial_on_strips W φ m family.profiles B p.tiny hs₀
  have hsaf := jump_safe family hh hb hδ p.tiny hT hcov
    (jump_history_fit m (by norm_num : (2:ℝ) ≤ 2) hδ (p.tiny.trans (by norm_num)))
  obtain ⟨K,u,hs⟩ : ∃ K u, SensorSetup W φ m B K u := ⟨_,_,hs l i⟩
  obtain ⟨a,G,L,C₀,δ₀,hG,hL,hC,hδ₀,hp⟩ := hp q m hs family hh hδ (hcapacity q m hδ)
  have hK : 2*max 0 K₂ ≤ historyExponent m := by linarith only [hcapacity q m hδ]
  have hpay := hs.pinned_initial_payment hb family hT hh hδ p.tiny hρ hK
  obtain ⟨r,hprepare⟩ := initial_prepared W φ m hb family.profiles
  refine ⟨q,m,K,a,δ₀,focusGrowth q.setup.M G L C₀,hδ₀,?_,hδ,?_⟩
  · intro n
    have := q.setup.nonneg
    have := zero_le_one.trans hG
    have := zero_le_one.trans hL
    unfold focusGrowth focusMultiplier focusFactor
    positivity
  filter_upwards [hp,hpay,hinit,hsaf,eventually_gt_atTop (0:ℝ)] with R hp hpay hinit hsaf hR
  filter_upwards [hp,hpay,hinit,hsaf,eventually_gt_atTop (0:ℝ)] with J hp hpay hinit hsaf hJ
  filter_upwards [hinit,eventually_ge_atTop (1:ℝ)] with C hinit hC₁
  filter_upwards [hinit] with Λ₁ hinit
  obtain ⟨n,he⟩ := hp
  obtain ⟨n₀,hc₀⟩ := hhistory q m family hh hδ (11*R) (2*J)
  refine ⟨n,n₀,r,?_⟩
  intro θ hθ hθ' M hM' Z hZ f
  refine ⟨large_exponent _ _ _,?_⟩
  intro σ hσ uσ
  obtain ⟨g₀⟩ := brief_full_rule q hσ uσ
  let g := g₀.single
  obtain ⟨b₀,g₁,δ,χ,B₀,D₅,hδ',hχ,hB₀,hD₅,hm₀⟩ := he θ M Z hZ hσ uσ g
  refine ⟨g,b₀,g₁,δ,χ,B₀,D₅,hδ',hχ,hB₀,hD₅,?_⟩
  obtain ⟨j,D₀,γ,η,hD₀,hγ,hη,hpay⟩ := hpay n₀ (f+2) hσ uσ
  refine ⟨j,D₀,γ,η,hD₀,hγ,hη,?_⟩
  obtain ⟨cP,hcp⟩ := uni_polynomial g b₀ a g₁ uσ (focusGrowth q.setup.M G L C₀ n) B₀ f j
  refine ⟨cP,?_⟩
  intro ε hε
  have hi₀ := hinit θ ⟨hθ,hθ'⟩ M hM' ε hε
  have hβ : β ≤ 1/100000000 := p.tiny
  have ht₁ : θ ≤ 1 := hθ'.trans (by norm_num)
  obtain ⟨N₁,h₁'⟩ := eventually_atTop.1 (hi₀.and (hsaf.and (eventually_ge_atTop (max 4096 (C+1)))))
  obtain ⟨N₀,h₀'⟩ := eventually_atTop.1 (hpay.and (hm₀.and ((Tangent.Radii.fits hθ ht₁).and
    ((Tangent.Radii.prepared hθ hM').and (Tangent.Radii.regime (zero_le_one.trans hC₁) hθ hθ')))))
  filter_upwards [hcp,uni_clip_data m b₀ a g₁ B₀ σ f,hM,Gauge.rooms_of_safe W φ m B (2*J) hM (by positivity),
    eventually_ge_atTop (N₀+1),eventually_ge_atTop (N₁+1),eventually_ge_atTop (10:ℝ),hprepare ρ (Nat.pos_of_ne_zero hρ),
    hc₀ ((f+2)*2+4),eventually_ge_atTop (uniClipErrorWeight (briefGain q hσ uσ)
      (focusGrowth q.setup.M G L C₀ n) B₀)] with A hpA htoll hg hr h₁ h₃ h₂ hprep hcell herr
  obtain ⟨s⟩ := hg
  refine ⟨hpA,s,?_⟩
  intro x₀ hx hrun N
  have hn : N₀ ≤ N := by unfold N;linarith only [h₁,Nat.lt_floor_add_one A]
  have hw : ∀ᶠ u in 𝓝 (-A,x₀,(0:State)), s.Room u := hr s
    (by change A ≤ - -A;rw [neg_neg]) (by change - -A ≤ (⌊A⌋₊:ℝ)+1;rw [neg_neg];exact (Nat.lt_floor_add_one A).le)
    (by change Trajectory.Body.Safe β (2*J) (- -A) x₀; rwa [neg_neg])
  obtain ⟨hpay,he,hf,hgrid,hreg⟩ := h₀' N hn
  have fit := hf (Nat.floor_le (by linarith only [h₂] : 0 ≤ A))
    (by linarith only [h₂,Nat.lt_floor_add_one A])
  have hm : MeasurableSet (Set.univ : Set (ℕ → Ω)) := MeasurableSet.univ
  let d := Board.create fit hβ hw (hgrid fit) hm
  have hdg := create_good_of_monotone fit hβ hw (hgrid fit) hm
    (fun _ hi => d.level_le le_rfl hi hreg)
  have hs := hdg.trans (Set.inter_univ _)
  have hn' : N₁ ≤ N := by unfold N;linarith only [h₃,Nat.lt_floor_add_one A]
  obtain ⟨hi₀,hsaf,hN⟩ := h₁' N hn'
  obtain ⟨hw₀,hg₀,hq⟩ := d.earlier_board_strength hx
  have hthrough : Through (s.rolling (-(-A,x₀,(0:State)).1) x₀) P (-A/100) (2*R) := by
    change Through (s.rolling (- -A) x₀) P (-A/100) (2*R)
    rw [neg_neg,s.rolling_at_base]
    intro i hi y hy hu
    exact hrun i hi y hy (hu.trans (by linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos]))
  have hdirs := (hi₀ A ⟨d.fit.low,d.fit.high⟩ s _ hw₀ d.room hthrough).2 d
  have hmatch := d.uni_init hw₀ hreg ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)
    hg₀ hq hdirs
  have hclean : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+2+60)*A)) := by
    rw [hs]
    exact hsaf d hx hrun (s.scheduled d.fit d.small (le_refl (Tangent.Radii.count N A θ)))
  obtain ⟨Λ,hΛ,hΛ',hc'⟩ := hcell d.room.self_of_nhds (neg_neg A) hx (earlier_board_cap hR hrun)
  obtain ⟨Y,hY,hy⟩ := (hprep d (neg_neg A) hx).2 (f+2)
  obtain ⟨D,D',D'',hD,hP,hD',hP',hD'',hP'',ht⟩ := he d hreg hx hrun hs.subset
  obtain ⟨Λ',hΛ₁,hΛ₂,hi⟩ := hpay d hreg hx hrun
  refine ⟨d,hmatch,hclean,hs,Λ,Λ',Y,hΛ,hΛ',hΛ₁,hΛ₂,hY,?_,D,D',D'',hD,hP,hD',hP',hD'',hP'',?_⟩
  · intro k hk y e hl hu hshort
    obtain ⟨hbare,hinit⟩ := hi hk hl hu hshort e (hy hk y e hl hu hshort hc')
    refine ⟨hbare,?_⟩
    intro a₁ b₁ ha₁ hb₁ x X H
    exact pinned_integer_initial (uni_trial_input_nn (d.earlier_board_strength hx).2.1
      (Nat.cast_nonneg _) x) hpA.2.2.2.1 (hinit ha₁ hb₁ x)
  intro k hk y hl hu hlong
  obtain ⟨e,he⟩ := ht hk y hl hu hlong
  refine ⟨e,?_⟩
  intro e' a₁ b₁ ha₁ hb₁ x X H
  obtain ⟨E₀,E₁,E₂,E₃,Y₀,Y₁,Y₂,Y₃,Y₄,hE₀,hE₁,hE₂,hY₀,hY₁,hY₂,hE₃,hY₃,hY₄,hboundary,hfar,htwin,hrect⟩ := he ha₁ hb₁ x
  have hw := uni_clip_errors_pay hρ W h₂ herr hE₁ hE₂ hE₃ hY₀ hY₁ hY₂ hY₃ hY₄
  have hH : 0 ≤ H := uni_trial_input_nn (d.earlier_board_strength hx).2.1 (Nat.cast_nonneg _) x
  have hprice := mul_le_mul_of_nonneg_right (uni_integer_error A K₂ s.pos.le) hH
  let err := uniClipErrors (briefGain q hσ uσ) (focusGrowth q.setup.M G L C₀ n)
    B₀ E₁ E₂ E₃ Y₀ Y₁ Y₂ Y₃ Y₄
  refine ⟨err,hw.1.mono hprice,fun b U => (hw.2 b U).mono hprice,?_,?_⟩
  · exact uni_clip_common hpA hfar (fun v => uni_clip_single_error v)
  constructor
  · exact pinned_clip_twins h₂ hZ hB₀ hpA htoll htwin hboundary
      (fun v => uni_clip_single_error v) (fun v => uni_clip_error v)
  exact rect_clip_twins h₂ hZ hB₀ hpA htoll hrect hboundary
    (fun v => uni_clip_single_error v) (fun v => uni_clip_error v)


/-- On the physical continuation interval every admissible scalar state
has one deterministic pair and one family of signed restart kernels. The
five initial estimates and both transport regimes apply to every quadruple
of real velocities. The choice of polynomial degree precedes the requested
accuracy at the initial scale. -/
theorem T_scalar_init_rect {ρ : ℕ} (hρ : ρ ≠ 0) (K₂ : ℝ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H) {Hₘ : ℝ} (hHₘ : 0 < Hₘ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup)
        (K : ℝ) (a : EarlierDrift) (δ₀ : ℝ) (c : ℕ → ℝ), 0 < δ₀ ∧ (∀ n, 0 ≤ c n) ∧ H ≤ historyExponent m ∧
      ∀ᶠ R in atTop, ∀ᶠ C in atTop, ∀ᶠ Λ₁ in atTop, ∃ n n₀ l : ℕ, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
      ∀ {M : ℝ}, 0 < M → ∀ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n)
      Z < (f:ℝ) ∧ ∀ {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100), ∃ (g : BriefRule q hσ) (b₀ g₁ : EarlierDrift) (δ χ B₀ D₅ : ℝ),
        0 < δ ∧ 0 < χ ∧ 0 ≤ B₀ ∧ 1 ≤ D₅ ∧
        ∃ (j : ℕ) (D₀ γ η : ℝ), 1 ≤ D₀ ∧ 0 < γ ∧ 0 < η ∧
        ∃ cP : ℕ, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ᶠ A in atTop, UniPolynomial g b₀ a g₁ uσ (c n) B₀ A f j cP ∧
        ∃ s : Gauge W φ m B A,
          ∀ {c₀ Q d₀ : ℝ}, Amplitude.Working β Hₘ (⌊A⌋₊:ℝ) A c₀ Q d₀ →
          let x₀ := Amplitude.state c₀ Q d₀
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          let r := Tangent.Radii.radius N A θ 0
          let G := Real.sqrt Q
          ∃ a₁ b₁, d.ScalarStart C Λ₁ ε c₀ Q d₀ a₁ b₁ ∧
          (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+2+60)*A)) ∧
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∃ (Λ Λ' : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ),
          MeasurableSet Λ ∧ (ν₀).real Λ ≤ 2*Real.exp (-H*A) ∧
          MeasurableSet Λ' ∧ (ν₀).real Λ' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          Bound ν₀ ρ Y (bareCost q A ((f+2)*2+4) (((f+2)*2+4)*l)) ∧
          (∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ) (e : s.Shot y),
           Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
           Real.exp y ≤ (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 →
           d.BriefBare e hσ Λ n₀ Y ∧
           ∀ l μ t u : ℝ,
             let X := Amplitude.startTrial r c₀ G d₀ a₁ b₁ l μ t u
             let H := Amplitude.startSize G (N^(-1/50:ℝ)) l μ t u
             d.PinnedInitial e hσ ρ (cP+1) X Λ Λ' H γ η D₀ K₂) ∧
          ∃ D D' D'' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          MeasurableSet D'' ∧ (ν₀).real D'' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          s.Shot y ∧ ∀ e : s.Shot y, ∀ l μ t u : ℝ,
            let X := Amplitude.startTrial r c₀ G d₀ a₁ b₁ l μ t u
            let H := Amplitude.startSize G (N^(-1/50:ℝ)) l μ t u
            ∃ err : (ℕ → Ω) → ℝ,
              Bound ν₀ ρ err (Real.exp (-K₂*N)*H) ∧
              (∀ (b : UnitTorus) (U : ℝ), Bound (twins W (testing U b)) ρ
                (fun v => err v.1 + err v.2) (Real.exp (-K₂*N)*H)) ∧
              d.UniClipCommon hk e X uσ g a n cP Z δ₀ (c n) D D' err ∧
              d.PinnedClipTwins hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅
                D D' D'' err ∧
              d.RectClipTwins hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅
                D D' D'' err := by
  have hb : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1 :=
    nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)
  filter_upwards [T_init_rect hρ (K₂+1) W φ hH,hb,uni_history_capacity H] with β hβ hb hcap
  filter_upwards [hβ] with B hB
  obtain ⟨q,m,K,a,δ₀,c,hδ₀,hc,hδ,h⟩ := hB
  refine ⟨q,m,K,a,δ₀,c,hδ₀,hc,(by linarith only [hcap q m hδ,hH]),?_⟩
  filter_upwards [h] with R h
  obtain ⟨J,h,hJ⟩ := (h.and (eventually_ge_atTop (Hₘ+1))).exists
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with C h hC
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with Λ₁ h hΛ
  obtain ⟨n,n₀,l,h⟩ := h
  refine ⟨n,n₀,l,?_⟩
  intro θ hθ hθ' M hM Z hZ f
  obtain ⟨hf,h⟩ := h hθ hθ' hM Z hZ
  refine ⟨hf,?_⟩
  intro σ hσ uσ
  obtain ⟨g,b₀,g₁,δ,χ,B₀,D₅,hδ,hχ,hB₀,hD₅,j,D₀,γ,η,hD₀,hγ,hη,cP,h⟩ := h hσ uσ
  refine ⟨g,b₀,g₁,δ,χ,B₀,D₅,hδ,hχ,hB₀,hD₅,j,D₀,γ,η,hD₀,hγ,hη,cP,?_⟩
  intro ε hε
  obtain ⟨N₀,hwindow⟩ := eventually_atTop.1 (Amplitude.scalar_first_window hHₘ hε.1)
  filter_upwards [h ε hε.1,eventually_ge_atTop (N₀+1),eventually_ge_atTop (128*J+1)] with A h hl hj
  obtain ⟨hpoly,s,h⟩ := h
  refine ⟨hpoly,s,?_⟩
  intro c₀ Q d₀ hw x₀ hrun N
  have hn : N₀ ≤ N := by unfold N; linarith only [hl,Nat.lt_floor_add_one A]
  have hnj : 128*J < N := by unfold N; linarith only [hj,Nat.lt_floor_add_one A]
  have hwin := hwindow N hn
  have hN : 6 ≤ N := by linarith only [hwin.1]
  have hN₀ : 0 ≤ N := by linarith only [hN]
  have hx := hw.valid hwin.1 hb hHₘ hJ hnj
  obtain ⟨d,hinit,hgood,hs,Λ,Λ',Y,hΛ₀,hΛ',hΛ₁,hΛ₂,hY,hbare,
    D,D',D'',hD,h₁,hD',h₂,hD'',h₃,hlong⟩ := h hx hrun
  obtain ⟨a₁,b₁,hstart⟩ := scalar_start_match hw hHₘ hwin hC hΛ hε.2
    (d.earlier_board_strength hx).2.2 d hinit
  refine ⟨d,a₁,b₁,hstart,hgood,hs,Λ,Λ',Y,hΛ₀,hΛ',hΛ₁,hΛ₂,hY,?_,
    D,D',D'',hD,h₁,hD',h₂,hD'',h₃,?_⟩
  · intro k hk y e hr hu hshort
    obtain ⟨h₁,h₂⟩ := hbare hk y e hr hu hshort
    refine ⟨h₁,?_⟩
    intro l μ t u X H
    let x := Amplitude.startScalars (Tangent.Radii.radius N A θ 0) c₀ (Real.sqrt Q) d₀ l μ t u
    have hc := (hstart.2.2.2.2.2.2.2 l μ t u).1
    have hpos : 0 ≤ H := by change 0 ≤ Amplitude.startSize (Real.sqrt Q) (N^(-1/50:ℝ)) l μ t u; unfold Amplitude.startSize; positivity
    exact pinned_scalar_initial_trial hN hc hpos (h₂ hstart.1 hstart.2.1 x)
  intro k hk y hr hu hlarge
  obtain ⟨hshot,he⟩ := hlong hk y hr hu hlarge
  refine ⟨hshot,?_⟩
  intro e l μ t u X H
  let x := Amplitude.startScalars (Tangent.Radii.radius N A θ 0) c₀ (Real.sqrt Q) d₀ l μ t u
  obtain ⟨err,he₁,he₂,h₄,h₅⟩ := he e hstart.1 hstart.2.1 x
  have hc := (hstart.2.2.2.2.2.2.2 l μ t u).1
  have hpos : 0 ≤ H := by change 0 ≤ Amplitude.startSize (Real.sqrt Q) (N^(-1/50:ℝ)) l μ t u; unfold Amplitude.startSize; positivity
  have hprice := scalar_exp_trial (K₂:=K₂) hN hc hpos
  exact ⟨err,he₁.mono hprice,fun b U => (he₂ b U).mono hprice,h₄,h₅⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end