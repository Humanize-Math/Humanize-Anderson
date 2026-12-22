import Critical.TangentDuoCoupled

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoDilateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData


namespace Room
open Cubic.Feed Cubic.Feed.Scalar
variable {h : g.Room (-M,x,0)} {e : State} {s₀ σ' : ℝ}

theorem reprice_ratio (hs : 0 < σ) (hu : σ ≤ σ') (q : ℝ) :
    q/σ' = σ/σ' * (q/σ) := by
  have ht := hs.trans_le hu
  field_simp
  ring

theorem ScalarRemainders.dilate (h₀ : h.ScalarRemainders e L s₀ y N σ)
    (hs : 0 < σ) (hu : σ ≤ σ') :
    h.ScalarRemainders e ((σ/σ') • L) s₀ y N σ' := by
  intro i hi t ht ht'
  have hc := h₀ i hi t ht ht'
  let a := Readout.reference h.data
  let V := h.records s₀ (readingVelocity s₀ x.2.1 e) i t
  let d := Meter.leading (kinetic x)
  let c := Meter.leadingMark (kinetic x) L
  let b := Cubic.Feed.Scalar.base law₀ V
  change |Cubic.Feed.Scalar.growth law₀ a t V - d*b^2| + |Cubic.Feed.Scalar.response law₀ a t V σ -
    (2*d*b*Cubic.Feed.Scalar.mark law₀ V σ + c*b^2)| ≤ _ at hc
  change |Cubic.Feed.Scalar.growth law₀ a t V - d*b^2| + |Cubic.Feed.Scalar.response law₀ a t V σ' -
    (2*d*b*Cubic.Feed.Scalar.mark law₀ V σ' + Meter.leadingMark (kinetic x) ((σ/σ') • L)*b^2)| ≤ _
  refine le_trans (add_le_add le_rfl ?_) hc
  have hv : Meter.leadingMark (kinetic x) ((σ/σ') • L) = σ/σ'*c := by
    unfold c Meter.leadingMark
    rw [map_smul,smul_eq_mul]
  have hw : Cubic.Feed.Scalar.response law₀ a t V σ' = σ/σ' * Cubic.Feed.Scalar.response law₀ a t V σ :=
    reprice_ratio hs hu _
  have hx : Cubic.Feed.Scalar.mark law₀ V σ' = σ/σ' * Cubic.Feed.Scalar.mark law₀ V σ := reprice_ratio hs hu _
  have hv' : Cubic.Feed.Scalar.response law₀ a t V σ' -
      (2*d*b*Cubic.Feed.Scalar.mark law₀ V σ' + Meter.leadingMark (kinetic x) ((σ/σ') • L)*b^2) =
      σ/σ' * (Cubic.Feed.Scalar.response law₀ a t V σ - (2*d*b*Cubic.Feed.Scalar.mark law₀ V σ + c*b^2)) := by
    rw [hv,hw,hx]
    ring
  have ht₀ := hs.trans_le hu
  rw [hv',abs_mul,abs_of_pos (div_pos hs ht₀)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one ht₀).mpr hu)

theorem EndRates.dilate (h₀ : h.EndRates e s₀ N σ K) (hn : 0 < N)
    (hk : 0 ≤ K) (hs : 0 < σ) (hu : σ ≤ σ') :
    h.EndRates e s₀ N σ' K := by
  intro i hi t ht ht'
  obtain ⟨hl,hr⟩ := h₀ i hi t ht ht'
  constructor
  · refine hl.trans ?_
    unfold endSlope
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu hk) (by positivity)) le_rfl
  intro ht₁
  have ht₀ := hs.trans_le hu
  have ha := div_pos hs ht₀
  have hb : σ/σ' ≤ 1 := (div_le_one ht₀).mpr hu
  let a := Readout.reference h.data
  let V := h.records s₀ (readingVelocity s₀ x.2.1 e) i t
  have hw : Cubic.Feed.Scalar.response law₀ a t V σ' = σ/σ' * Cubic.Feed.Scalar.response law₀ a t V σ :=
    reprice_ratio hs hu _
  have hx : Cubic.Feed.Scalar.mark law₀ V σ' = σ/σ' * Cubic.Feed.Scalar.mark law₀ V σ := reprice_ratio hs hu _
  change |Cubic.Feed.Scalar.response law₀ a t V σ'| ≤ endSlope K N (1/N) (-(2*β)*M) (-β*M) t
    |Cubic.Feed.Scalar.mark law₀ V σ'|
  rw [hw,hx,abs_mul,abs_mul,abs_of_pos ha]
  refine (mul_le_mul_of_nonneg_left (hr ht₁) ha.le).trans ?_
  unfold endSlope
  rw [mul_add,mul_left_comm (σ/σ') (K/N)]
  exact add_le_add (mul_le_of_le_one_left (by positivity) hb) le_rfl

end Room
namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}


open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0


/-- Laws common to both meshes and independent of the normalization of a specific perturbation. -/
structure PathInputs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R f d₀ N M : ℝ)
    (hu : β ≤ 1/100000000) : Prop where
  turn : TurnPrices W φ m B J R f d₀ N
  law : TurnLaw W φ m B f d₀ M
  evidence : EvidenceLift W φ m B J R f d₀ N
  moving : MovingProbes m
  back : BackLaw W φ m B f d₀ M
  scalar : ScalarAtBase W φ m B J N hu
  origin : OriginAtBase W φ m B J N hu
  masses : MassSwitchLaw W φ m B M
  ordinary : OrdinaryLaw W φ m B J R N
  reflected : ReflectedLaw W φ m B N
  fold : FoldLift W φ m B J R f d₀ N
  angle : AngleLaw W φ m B J R N

/-- All the size thresholds here are independent of the point in the slab. -/
structure PairThresholds (C C₀ K₀ H J R β N M θ : ℝ) : Prop where
  first : Regime C N θ
  last : Regime C M θ
  cost : C₀ ≤ Real.exp (β/2*M)
  regular : 100 ≤ Real.log N
  wide : Cubic.Feed.Wide N
  left : Cubic.Feed.Early β M
  right : Cubic.Feed.Early (β/4) M
  large : 800 ≤ M
  largeN : 2 ≤ N
  mass : J ≤ M
  height : 320*R ≤ Tangent.Origin.root N
  scalar : 6*H ≤ Tangent.Origin.root N^2
  regularity : 2*H^5 ≤ Tangent.Origin.root N^2
  small : H ≤ Tangent.Origin.root N^75
  speed : 64*(J+40) ≤ Tangent.Origin.root N
  cap : 100*C ≤ N^(1/50:ℝ)
  mark : 100*C*markPrice H ≤ N^(1/50:ℝ)
  drift : 100*C*endPrice K₀ 2 ≤ N^(1/50:ℝ)
  cov : 100*C*endPrice K₀ (markPrice H) ≤ N^(1/50:ℝ)
  terminal : 100*C*C₀ ≤ N^(1/50:ℝ)

variable {C₀ K₀ : ℝ}

theorem pair_thresholds (hc : 1 ≤ C) (hθ : 0 < θ) (hθ' : θ ≤ 1/5000)
    (hb : 0 < β) (C₀ K₀ H J R : ℝ) :
    ∀ᶠ N in atTop, ∀ M ≥ N, PairThresholds C C₀ K₀ H J R β N M θ := by
  have hr := regime (zero_le_one.trans hc) hθ hθ'
  have hg := Tangent.Origin.grows
  have h₂ := (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp hg
  have h₇ := (tendsto_pow_atTop (show (75:ℕ) ≠ 0 by decide)).comp hg
  have h₁ := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)
  have ht := Real.tendsto_exp_atTop.comp
    ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop
      (show 0 < β/2 by positivity))
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (hr.and ((Cubic.Feed.early hb).and
      ((Cubic.Feed.early (show 0 < β/4 by positivity)).and
       (ht.eventually (eventually_ge_atTop C₀)))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (800:ℝ),eventually_ge_atTop J,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100), Cubic.Feed.wide,
    hg.eventually (eventually_ge_atTop (320*R)),hg.eventually (eventually_ge_atTop (64*(J+40))),
    h₂.eventually (eventually_ge_atTop (6*H)),h₂.eventually (eventually_ge_atTop (2*H^5)),
    h₇.eventually (eventually_ge_atTop H),h₁.eventually (eventually_ge_atTop (100*C)),
    h₁.eventually (eventually_ge_atTop (100*C*markPrice H)),
    h₁.eventually (eventually_ge_atTop (100*C*endPrice K₀ 2)),
    h₁.eventually (eventually_ge_atTop (100*C*endPrice K₀ (markPrice H))),
    h₁.eventually (eventually_ge_atTop (100*C*C₀))]
      with N hN hM hJ hn hw hR hv hσ hκ hH hC hm hd hcov hterm
  intro M hNM
  obtain ⟨h₀,h₃,h₄,h₅⟩ := hT M (hN.trans hNM)
  exact ⟨(hT N hN).1,h₀,h₅,hn,hw,h₃,h₄,hM.trans hNM,by linarith only [hM],hJ.trans hNM,
    hR,hσ,hκ,hH,hv,hC,hm,hd,hcov,hterm⟩

theorem pair_radius (h : PairThresholds C C₀ K₀ H J R β N M θ) (p : Fit N M θ) :
    (N^θ)^(1/8:ℝ) ≤ Real.sqrt N ∧ (M^θ)^(1/8:ℝ) ≤ Real.sqrt N := by
  have hn := zero_le_one.trans p.positive.le
  have hm := hn.trans p.low
  rw [← Real.rpow_mul hn,← Real.rpow_mul hm,Real.sqrt_eq_rpow]
  have h₂ : M ≤ N^2 := by nlinarith only [p.high,h.largeN]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le p.positive.le (by linarith only [h.first.short])
  refine (Real.rpow_le_rpow hm h₂ (by have := h.first.power; positivity)).trans ?_
  rw [← Real.rpow_natCast_mul hn]
  exact Real.rpow_le_rpow_of_exponent_le p.positive.le (by norm_num; linarith only [h.first.short])

/-- Only the two step estimates will be used at a variable comparison price. -/
def PairSteps (d : Board g (-M,x,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀) (e : State) (C σ : ℝ) : Prop :=
  ∀ (hn : Regime C N θ) (ha : Regime C M θ) (hg : 0 < x.2.1)
    (hq : x.2.1^2 * N ≤ 64) (hu : x.2.1^2 * M ≤ 64),
    let X := readingVelocity (r₀) x.2.1 e
    let Y := readingVelocity (s₀) x.2.1 e
    let S := N^(1/50:ℝ)*σ
    (∀ i < (endIndex), d.physicalReadings.StationaryStep
      ((hn.geometry d.fit hg hq).budget hn.ready) X S i) ∧
    (∀ i < p.grid.part.count, p.terminalRows.StationaryStep
      ((p.grid.geometry ha hg hu).budget ha.ready) Y S i)

/-- The two point estimates reduce to the propagation inequalities under
a common trial price. -/
theorem simultaneous (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hb : β ≤ 1/100000000) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hC : 1 ≤ C) (C₀ : ℝ) (hK₀ : 0 ≤ K₀) (hf : 0 < f)
    (hθ : 0 < θ) (hu : θ ≤ 1/5000) (hd₀ : 0 ≤ δ) (hd : δ < 1/200)
    (hK : Meter.LeadingBounds K) (hH : Meter.LeadingBounds H) (hKH : 2*K ≤ β*H)
    (d₀ : ℝ) :
    ∀ᶠ N in atTop, ∀ {M M₀ D₀ r l σ u : ℝ} {g : Gauge W φ m B M}
      {b : ℝ → State} {L : Coordinates.Kinetic} (d : Board g (-M,b r,0) N θ M₀)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      PathInputs W φ m B J R f d₀ N M hb →
      MeanPath.Interior (g.sample (b r)) P R u → Trajectory.Body.Safe β J M (b r) →
      g.FreeLevel (b r) → ‖kinetic (b r)‖ ≤ Meter.radius →
      N*(b r).2.1^2 ∈ Icc (2:ℝ) 64 → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed M N J σ b r →
      |σ⁻¹*l| ≤ 800/Real.sqrt N →
      let e := arcDirection b r l (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N M θ 0) (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius M M θ 0) (b r).2.1 e
      g.TerminalControl (b r) e (C₀*σ) →
      d.room.self_of_nhds.ScalarRemainders e L (Tangent.Radii.radius N M θ 0) (-(2*β)*M) N σ →
      d.room.self_of_nhds.EndRates e (Tangent.Radii.radius N M θ 0) N σ K₀ →
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀ →
      d.PairSteps p e C σ →
      ∃ p₁ p₂ : Tangent.Budget, p₁.J = (Tangent.Radii.count N M θ) ∧ p₂.J = p.grid.part.count ∧
        d.physicalReadings.Axis p₁ X (N^(1/50:ℝ)*σ) ∧ p.terminalRows.Axis p₂ Y (N^(1/50:ℝ)*σ) := by
  filter_upwards [pair_thresholds hC hθ hu q.beta C₀ K₀ H J R,
    both_starts W φ m B J hb hJ C] with N hf₀ hfirst
  intro M M₀ D₀ r l σ u g b L d p h hi hx fr hkin hband hs hL hmass hsl
    e X Y hpay herr hend hprob hstep
  have t := hf₀ _ d.fit.low
  let h₀ := d.room.self_of_nhds
  have hge : h₀.data.g = (b r).2.1 := (values h₀.pos (b r) h₀.inside).2.1
  have hg := h₀.data.g_positive.trans_eq hge
  have hq : (b r).2.1^2*N ≤ 64 := (mul_comm _ _).le.trans hband.2
  have hq' := (h₀.plate_strength (plate_at_base hx) d.fit).2.1
  rw [hge,le_div_iff₀ g.pos] at hq'
  let p₁ := (t.first.geometry d.fit hg hq).budget t.first.ready
  let p₂ := (p.grid.geometry t.last hg hq').budget t.last.ready
  obtain ⟨hρ,hρ'⟩ := pair_radius t d.fit
  have haxis := d.both_axes p (p₂:=p₂) rfl hC hρ' rfl hK₀ t.drift t.cov t.terminal
    (p:=p₁) rfl hC t.first t.cap t.mark hρ rfl hi hx hs hL hmass hsl hJ t.mass t.large t.wide
    h.turn h.law fr hf t.left t.right h.evidence h.moving hR t.height hpay t.cost h.back h.scalar
    hkin hband hK hH hKH t.scalar t.regularity t.small h.origin h.masses hd t.speed h.ordinary
    h.reflected hd₀ h.fold h.angle t.regular hprob herr hend
  have hseed := hfirst d p hi hx fr hs hmass hL hsl p₁ hC le_rfl
  obtain ⟨h₁,h₂⟩ := hstep t.first t.last hg hq hq'
  exact ⟨p₁,p₂,rfl,rfl,haxis hseed.1 hseed.2.1 hseed.2.2.1 hseed.2.2.2 h₁ h₂⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
