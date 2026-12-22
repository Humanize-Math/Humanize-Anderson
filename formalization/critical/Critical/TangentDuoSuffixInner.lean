import Critical.TangentDuoSuffixRates
import Critical.TangentDuoSuffixAngle

/-! Continuation of the projected covariance transport past the usual outer
stop. The sole restriction on the time cut is the discounted terminal mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance suffixInnerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1410000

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

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}



open Cubic.Feed (packet limitAt contrastPath relativeJumps Wide)
local notation "dir" => TwoLoop.Return.Difference.direction


open Cubic.Feed (cubicGap)

variable {h}

include hw in
theorem PathProbes.open_jumps
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hy' : y < endTime) (q₀ : g.Shot y)
    (hn₀ : Wide N) (ha : TurnPrices W φ m B J R f d₀ N)
    (hl : TurnLaw W φ m B f d₀ M) (fr : g.FreeLevel x) (hf : 0 < f)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (q₁ : g.Shot (endTime)) :
    h.JumpTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀ := by
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t

  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let v := forward t x.2.1 X
  obtain ⟨D,hmatch,hbound,hprice⟩ := hl
  have hm : ∀ l ∈ Ico i j, ∀ h₀ : l < g.grid.k, h.MatchedSwitch h₀ v σ f D := by
    intro l hl h₀
    unfold v
    rw [hv]
    exact hmatch h h₀ hw hg' hs.le hsp (d.2 l ⟨hl.1,hl.2.trans_le hk⟩ h₀)
  have hc : ((Finset.Ico i j).card:ℝ) ≤ N^2/8 := by
    rw [Nat.card_Ico]
    have h₀ := (Nat.cast_le.mpr ((Nat.sub_le j i).trans q₀.bound)).trans g.grid.count
    refine h₀.trans ?_
    have hN := zero_lt_one.trans p.positive
    linarith only [mul_le_mul_of_nonneg_right ha.2.2.2 g.pos.le,
      mul_le_mul_of_nonneg_left p.high hN.le,sq_nonneg N]
  have htotal : Cubic.jumps g.grid.logPoint (h.kineticTrace t X) i j ≤ σ/N :=
    hbound h X hi hx fr q₀ hy'.le hg' hn₀.1 p.low hs.le (by rw [hv]; exact hsp) hm
  refine ⟨d.1,pay_turns (Readout.reference h.data) hn₀ hs hc htotal ?_⟩
  intro n hn'
  have hu : n+1 ≤ g.grid.firstFace (endTime) := (show n+1 ≤ j from hn'.2).trans hk
  obtain ⟨hk₀,he₀⟩ := duo_face g hr ht hu
  let z := g.grid.logPoint (n+1)
  have hz : r ≤ z := (g.scheduled p hb (Nat.zero_le _)).arc.2.trans
    (g.grid.logPoint_mono (Nat.succ_le_succ hn'.1))
  have hsmall := (he₁.small z he₀.le).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
  have hright : n < g.grid.k := Nat.lt_of_succ_lt hk₀
  refine h.switch_info hw hi hx fr p hs hn₀ hf ha he hprice q₀ hy'.le t X hn'.2 hk₀
    (hm n hn' hright) (hr.trans hz) he₀ (hn₀.reach_one (Alarm.Mass.pos z) hsmall).2 ?_ ?_
  · rw [hv]
    exact d.1 n ⟨hn'.1,(Nat.le_succ n).trans hu⟩ hright (g.grid.arc_right n) ⟨hz,he₀⟩
  rw [hv]
  exact d.1 (n+1) ⟨hn'.1.trans (Nat.le_succ n),hu⟩ hk₀ (g.grid.arc_left (n+1)) ⟨hz,he₀⟩

include hw in
theorem JumpTests.open_third
    (d : h.JumpTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hy' : y < endTime) (q₀ : g.Shot y)
    (hn₀ : Wide N) (hf : FoldLift W φ m B J R f d₀ N)
    (hm : MovingProbes m) (he₁ : Cubic.Feed.Early β M) (hy₀ : -M/100 ≤ y) (q₁ : g.Shot (endTime)) :
    h.ThirdTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀ := by
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t

  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hstart : r ≤ y := (first_early p).trans hy₀
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let V := h.records t X
  have he' : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Evidence law₀ (V n z) (radiusTime z) N σ ∧ FoldData law₀ (V n z) (radiusTime z) N σ) := by
    intro n hn' z hz hu
    have hc := hn'.2.trans hk
    obtain ⟨hl,_⟩ := duo_face g hr ht hc
    have hw₁ : z ∈ Ico r (endTime) := ⟨hu.1,hu.2.trans_lt hy'⟩
    have hu₀ : h.DuoProbe hl.le hz (forward t x.2.1 X) N σ f d₀ := by
      rw [hv]
      exact d.1 n ⟨hn'.1,hc⟩ hl hz hw₁
    exact ⟨he p hi hx h hw hs.le t X hl hz (hr.trans hu.1) hw₁.2 hu₀,
      hf p hi hx h hw hs.le t X hl hz (hr.trans hu.1) hw₁.2 hu₀⟩
  have hp : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Cubic.Feed.triplePieces law₀ (V n z) (radiusTime z) N σ) :=
    fun n hₙ z hz hu => (he' n hₙ z hz hu).2.pieces hn₀ hs.le
  have hb₀ : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Cubic.Balanced law₀ (V n z)) :=
    fun n hₙ z hz _ => h.records_balanced hm t X (hₙ.2.trans q₀.bound) hz
  have hv₀ := Cubic.Feed.advance_third (a:=Readout.reference h.data) hn₀ hs
    g.grid.logPoint_mono (g.scheduled p hb (Nat.zero_le _)).arc
    (g.grid.first_le (hstart.trans q₀.arc.2)) hstart hp hb₀
    (fun n hₙ z hz _ k l j' => Cubic.Feed.variation_actual
      (h.active (hₙ.2.trans q₀.bound) hz) (h.safe_meas (hₙ.2.trans q₀.bound))
      (h.finite_jet hw (hₙ.2.trans q₀.bound) (forward t x.2.1 X)) k l j') d.2.2
  refine ⟨d.1,?_,d.2.1,?_⟩
  · intro p' q' l
    have hz : r ∈ g.grid.arc i := (g.scheduled p hb (Nat.zero_le _)).arc
    have hu := (he' i ⟨le_rfl,g.grid.first_le (hstart.trans q₀.arc.2)⟩ r hz ⟨le_rfl,hstart⟩).1
    have hsmall := (he₁.small r (hstart.trans hy'.le)).trans
      (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
    exact hu.first (hn₀.reach_one (Alarm.Mass.pos r) hsmall).2 hn₀ hs.le
      (TwoLoop.Return.Difference.direction_bound p' q') (Readout.reference h.data) l
  intro n hn' z hz hu i' j' l
  have hh := hn'.2.trans q₀.bound
  obtain ⟨he₀,Y,hY,hv₁,hc,hμ⟩ := he' n hn' z hz hu
  have hsmall := (he₁.small z (hu.2.trans hy'.le)).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
  have hl : Low (dir i' j') := TwoLoop.Return.Difference.direction_bound _ _
  have hx₀ := he₀.trace (hn₀.reach_one (Alarm.Mass.pos z) hsmall).2 hn₀ hs.le hl
  have hs₀ : Cubic.Feed.Loops law₀ (Readout.reference h.data) z (V n) :=
    Cubic.Feed.loops_of_active (h.active hh hz) (h.safe_meas hh)
      (h.finite_jet hw hh (forward t x.2.1 X)) (hb₀ n hn' z hz hu)
  exact Cubic.Feed.reflected_cubic hs₀ hn₀ hs hsmall hY hv₁ hc hμ
    (fun k l j' => hv₀ k l j' n hn' z hz hu) hl hx₀ l

include hw in
theorem ThirdTests.open_layers
    (d : h.ThirdTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hy' : y < endTime) (q₀ : g.Shot y)
    (hn₀ : Wide N) (ha : WholeAngle W φ m B J R N) (q₁ : g.Shot (endTime)) :
    h.LayerTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀ := by
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t
  have he' (n) (hn' : n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)))
      (z) (hz : z ∈ g.grid.arc n) (hu : z ∈ Ico r (endTime)) :
      Evidence law₀ (h.records t X n z) (radiusTime z) N σ := by
    obtain ⟨hk,_⟩ := duo_face g hr ht hn'.2
    exact he p hi hx h hw hs.le t X hk hz (hr.trans hu.1) hu.2
      (by rw [hv]; exact d.1 n hn' hk hz hu)

  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hstart : g.grid.logPoint 0 ≤ r :=
    (g.grid.logPoint_mono (Nat.zero_le _)).trans (g.scheduled p hb (Nat.zero_le _)).arc.1
  refine ⟨d.1,d.2.1,d.2.2.1,?_⟩
  intro n hn' z hz hu i j l
  have hh := hn'.2.trans q₀.bound
  obtain ⟨Y,hY,hv₀,hc,_⟩ := he' n ⟨hn'.1,hn'.2.trans hk⟩ z hz ⟨hu.1,hu.2.trans_lt hy'⟩
  refine ⟨d.2.2.2 n hn' z hz hu i j l,?_⟩
  have hω : (Readout.reference h.data).ω (-(dir i j)) = (Readout.reference h.data).ω (dir i j) :=
    TwoLoop.Physical.symbol_even (G:=h.data.G) _
  exact Cubic.Feed.plain_force (LoopReflection.real_tangent h hw hh hz t X (dir i j))
    (by rw [Cubic.coeff,Cubic.coeff,multiplier,multiplier,hω]) hn₀ hs.le
    (ha p hi hx h t X (duo_face g hr ht (hn'.2.trans hk)).1 hz r hstart i j l) hY hv₀ hc

include hw in
theorem LayerTests.open_tests
    (d : h.LayerTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀)
    (obs : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hm : MovingProbes m) (hy' : y < endTime) (q₀ : g.Shot y)
    (hn₀ : Wide N) (he₁ : Cubic.Feed.Early β M)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hC : 0 ≤ C) (hc : g.TerminalControl x e (C*σ))
    (h₀ : WholeModes W φ m B J R N) (q₁ : g.Shot (endTime))
    (hl : BackLaw W φ m B f d₀ M) (fr : g.FreeLevel x)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (hdisc : Real.exp (y-(endTime))*(C*σ) ≤ tangentSize (Tangent.Origin.root N) σ/4) :
    let t := Tangent.Radii.radius N M θ 0
    h.LoopInputs e t y N σ f d₀ := by
  intro t
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t
  have he' (n) (hn' : n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)))
      (z) (hz : z ∈ g.grid.arc n) (hu : z ∈ Ico r (endTime)) :
      Evidence law₀ (h.records t X n z) (radiusTime z) N σ := by
    obtain ⟨hk,_⟩ := duo_face g hr ht hn'.2
    exact he p hi hx h hw hs.le t X hk hz (hr.trans hu.1) hu.2
      (by rw [hv]; exact d.1 n hn' hk hz hu)
  have hz₀ : ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ z ∈ g.grid.arc n,
      z ∈ Icc r (endTime) →
        Cubic.Feed.ZeroTest law₀ z (h.records t X n z) (tangentSize (Tangent.Origin.root N) σ) := by
    intro n hn' z hz hu
    refine h.zero_on_closed hw t X hr ht hn'.2 ?_ hz hu
    intro w hw' hw₀
    obtain ⟨U,hu₁,hu₂,_,ha,_⟩ := he' n hn' w hw' hw₀
    exact Cubic.Warm.zero_test hu₁ hu₂ (ha.trans (mul_le_mul_of_nonneg_left
      (hn₀.duo hs.le) (Alarm.Mass.pos w).le))
  have hm₀ : radiusTime (endTime)*‖h.massSignal t X (g.grid.firstFace (endTime)) (endTime)‖ ≤
      C*σ := by
    rw [show X = readingVelocity t x.2.1 e from rfl,
      h.signal_physical hw q₁ (p.pos (Nat.zero_le _))]
    exact hc h hw q₁
  obtain ⟨_,hD,_,h₂⟩ := hl
  have hfe : Cubic.Feed.fees g.grid.logPoint (h.massSignal t X)
      (g.grid.firstFace r) (g.grid.firstFace (endTime)) ≤ σ/N := by
    refine h₂ h X hi hx fr q₁ le_rfl hg' p.positive.le p.low hs.le ?_ ?_
    · rw [hv]
      exact hsp
    intro n hₙ hₖ
    rw [hv]
    exact hD h hₖ hw hg' hs.le hsp (obs.2 n hₙ hₖ)
  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  refine ⟨d.1,d.2.1,d.2.2.1,?_⟩
  intro n hn' z hz hu i j l
  have hh := hn'.2.trans q₀.bound
  have hv₀ : radiusTime z*‖Cubic.Feed.B law₀ (h.records t X n z) 0‖ ≤
      tangentSize (Tangent.Origin.root N) σ := by
    rw [← h.massSignal_norm hw t X hh z]
    have ha : 0 ≤ tangentSize (Tangent.Origin.root N) σ := by
      have hh' : 0 < Tangent.Origin.root N := by linarith only [hn₀.2.1]
      unfold tangentSize
      positivity
    refine Cubic.Feed.discounted (F:=h.massFeed t X) g.grid.logPoint_mono q₁.arc ha
      ?_ ?_ (hfe.trans (hn₀.small_fee hs.le)) ⟨hn'.1,hn'.2.trans hk⟩ hz
      ⟨hu.1,hu.2.trans hy'.le⟩ ?_
    · intro l hl z hz _
      exact h.massSignal_deriv hw hm t X (hl.2.trans q₁.bound) hz
    · intro l hl z hz hv'
      have hₗ := hl.2.trans q₁.bound
      exact h.massFeed_price hw hm t X hₗ hz ha
        ((h.ordinary_mass t X hₗ hz hi hx p hR hN).trans hn₀.small_mean) (hz₀ l hl z hz hv')
    · refine (mul_le_mul_of_nonneg_left hm₀ (Real.exp_pos _).le).trans ?_
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hu.2])) (mul_nonneg hC hs.le)).trans hdisc
  have hζ := he' n ⟨hn'.1,hn'.2.trans hk⟩ z hz ⟨hu.1,hu.2.trans_lt hy'⟩
  have hz₁ := h.ordinary_mass t X hh hz hi hx p hR hN
  have hz₂ := (h₀ p hi hx h t X (duo_face g hr ht (hn'.2.trans hk)).1 hz).1
  have hsmall := (he₁.small z (hu.2.trans hy'.le)).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
  exact h.loop_pieces hw hm t X hh hz hζ hsmall hn₀ hs.le ⟨hz₁,hz₂,hv₀⟩
    (TwoLoop.Return.Difference.direction_bound i j) l (d.2.2.2 n hn' z hz hu i j l)

include hw in
theorem LoopInputs.open_tests
    (d : h.LoopInputs e (Tangent.Radii.radius N M θ 0) y N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : DuoLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hm : MovingProbes m) (hf : WholeModes W φ m B J R N) (hy' : y < endTime) (q₀ : g.Shot y) :
    let t := Tangent.Radii.radius N M θ 0
    h.LoopTests t (readingVelocity t x.2.1 e) (Real.log t) y N σ := by
  intro t
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  have q₁ : g.Shot (endTime) := g.strip_shot (hr.trans ht.le) le_rfl
  have hh := g.grid.first_le (hy'.le.trans q₁.arc.2)
  constructor
  · intro n hn' z hz hu
    obtain ⟨hk,_⟩ := duo_face g hr ht hn'.2
    refine h.zero_on_closed hw t X hr ht hn'.2 ?_ hz hu
    intro w hw' hw₀
    exact he p hi hx h hw hs.le t X hk hw' (hr.trans hw₀.1) hw₀.2
      (by rw [hv]; exact d.1 n hn' hk hw' hw₀)
  refine d.2.integrated (zero_lt_one.trans p.positive) hs g.grid.logPoint_mono
    (g.scheduled p hb (Nat.zero_le _)).arc ?_ ?_
  · intro n h₁ z hz hu
    have hk := h₁.2.trans q₀.bound
    refine ⟨?_,h.kineticTrace_deriv hw hm t X hk hz,rfl,h.records_real hw hk t X z,
      (hf p hi hx h t X (duo_face g hr ht (h₁.2.trans hh)).1 hz).2⟩
    exact Cubic.Feed.loops_of_active (h.active hk hz) (h.safe_meas hk)
      (h.finite_jet hw hk (forward t x.2.1 X)) (h.records_balanced hm t X hk hz)
  intro z k
  have hω : (Readout.reference h.data).ω (-k) = (Readout.reference h.data).ω k :=
    TwoLoop.Physical.symbol_even (G:=h.data.G) k
  rw [Cubic.coeff,Cubic.coeff,multiplier,multiplier,hω]

end Room
end Gauge
end Critical.Shield.Method.Vary
