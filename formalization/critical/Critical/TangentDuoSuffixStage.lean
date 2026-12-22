import Critical.TangentDuoSuffixOuter
import Critical.TangentDuoSuffixInner

/-! The second signed momentum difference and the resulting kinetic
derivative on the entire physical path, including the last incoming face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSuffixStageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1120000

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


variable {H : ℝ} {w : Fast}
local notation "η" => Tangent.Origin.root N


open Cubic.Feed (Bends endSlope matrixBudget)


open Cubic.Feed (endMass meanSize traceBudget)
variable {U : ℝ}

def Curved (h : g.Room (-M,x,0)) (e : State) (s₀ N σ U : ℝ) : Prop :=
  let X := readingVelocity s₀ x.2.1 e
  let r := Real.log s₀
  let V := h.records s₀ X
  ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ z ∈ g.grid.arc n,
    z ∈ Icc r (endTime) →
      Bends law₀ z (V n z) (endSlope 1 N σ r (endTime) z 0 +
        2048*(U/N)*‖h.kineticTrace s₀ X n z‖)

def TraceRate (h : g.Room (-M,x,0)) (e : State) (s₀ N σ K : ℝ) : Prop :=
  let X := readingVelocity s₀ x.2.1 e
  let r := Real.log s₀
  Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (g.grid.firstFace (endTime)) r (endTime)
    (fun n t => ‖h.kineticForce s₀ X n t‖ ≤
      endSlope K N σ r (endTime) t ‖h.kineticTrace s₀ X n t‖)

def TraceBound (h : g.Room (-M,x,0)) (e : State) (s₀ _N σ K : ℝ) : Prop :=
  let X := readingVelocity s₀ x.2.1 e
  let r := Real.log s₀
  Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (g.grid.firstFace (endTime)) r (endTime)
    (fun n t => ‖h.kineticTrace s₀ X n t‖ ≤ K*σ)

def LateResponse (h : g.Room (-M,x,0)) (e : State) (s₀ N σ K : ℝ) : Prop :=
  let X := readingVelocity s₀ x.2.1 e
  let r := -(2*β)*M
  let V := h.records s₀ X
  ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ z ∈ g.grid.arc n,
    z ∈ Ico r (endTime) →
      |Cubic.Feed.Scalar.response law₀ (Readout.reference h.data) z (V n z) σ| ≤
        endSlope K N (1/N) r (endTime) z |Cubic.Feed.Scalar.mark law₀ (V n z) σ|

include hw in
theorem PathProbes.curved
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hm : MovingProbes m)
    (hn₀ : Wide N)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hC : 0 ≤ C) (hc : g.TerminalControl x e (C*σ))
    (q₁ : g.Shot (endTime)) (hl : BackLaw W φ m B f d₀ M) (fr : g.FreeLevel x)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (hz : WholeModes W φ m B J R N) 
    (ha : WholeAngle W φ m B J R N) (hU : 0 ≤ U) (hp : PairModes W φ m B J R N U)
    (htr : TurnPrices W φ m B J R f d₀ N) (htl : TurnLaw W φ m B f d₀ M)
    (hf : 0 < f) (hfold : FoldLift W φ m B J R f d₀ N)
    (hu : 4*C ≤ Tangent.Origin.root N^20) (hlog : 100*Real.log N ≤ N) :
    h.Curved e (Tangent.Radii.radius N M θ 0) N σ U := by
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  let r := Real.log t
  let u₀ := (endTime)-Real.log N/2
  have ha₀ : -M/100 ≤ u₀ := by
    unfold u₀
    linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,hlog,p.low,g.pos]
  have hcut : u₀ < endTime := by unfold u₀; linarith only [hn]
  have hr : -M ≤ r := duo_start p hn
  have ht := ((first_early p).trans ha₀).trans_lt hcut
  have q₀ : g.Shot u₀ := g.strip_shot (hr.trans ((first_early p).trans ha₀)) hcut.le
  have hcv := d.open_jumps hw p hn hb hi hx he hs hcut q₀ hn₀ htr htl fr hf hg' hsp he₁ q₁
  have h₃ := hcv.open_third hw p hn hb hi hx he hs hcut q₀ hn₀ hfold hm he₁ ha₀ q₁
  have h₂ := h₃.open_layers hw p hn hb hi hx he hs hcut q₀ hn₀ ha q₁
  have h₁ := h₂.open_tests hw d p hn hb hi hx he hs hm hcut q₀ hn₀ he₁ hR hN hC hc hz q₁
    hl fr hg' hsp (hn₀.log_margin hs.le hu)
  have htests := h₁.open_tests hw p hn hb hi hx (by
    intro M' θ' g' x' u' σ' fit int safe w hw' hσ a X' j' hj' y' ht' hl' hr' hz'
    obtain ⟨Y,hY,hv',_,hp',_⟩ := he fit int safe w hw' hσ a X' hj' ht' hl' hr' hz'
    exact Cubic.Warm.zero_test hY hv' (hp'.trans (mul_le_mul_of_nonneg_left
      (hn₀.duo hσ) (Alarm.Mass.pos y').le))) hs hm hz hcut q₀
  intro n hn' z hz' hzt
  obtain ⟨hk,hfirst⟩ := duo_face g hr ht hn'.2
  have hN' := zero_lt_one.trans_le hn₀.1
  rcases lt_or_ge z u₀ with hpre|hpost
  · have hh : n ≤ g.grid.firstFace u₀ := by
      by_contra! hgt
      exact (not_lt_of_ge ((q₀.arc.2.trans
        (g.grid.logPoint_mono hgt)).trans hz'.1)) hpre
    have hc' := htests.2 n ⟨hn'.1,hh⟩ z hz' ⟨hzt.1,hpre.le⟩
    exact (hc'.bends hU hN' (fun l => hp p hi hx h t X hk hz' l)).increase
      (add_le_add (hn₀.first_rate hs.le) le_rfl)
  refine Bends.increase (D:=endSlope 1 N σ r (endTime) z 0) ?_
    (le_add_of_nonneg_right (by positivity))
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  have hlate (w : ℝ) (hw₁ : w ∈ g.grid.arc n) (hw₂ : w ∈ Ico u₀ (endTime)) :
      Bends law₀ w (h.records t X n w) (endSlope 1 N σ r (endTime) w 0) := by
    have hu' := ((first_early p).trans ha₀).trans hw₂.1
    have ev := he p hi hx h hw hs.le t X hk hw₁ (hr.trans hu') hw₂.2
      (by rw [hv]; exact d.1 n hn' hk hw₁ ⟨hu',hw₂.2⟩)
    have hsmall := (he₁.small w hw₂.2.le).trans (one_div_le_one_div_of_le hN' p.low)
    exact ev.last_bend (hn₀.reach_one (Alarm.Mass.pos w) hsmall).2 hn₀ hs.le hw₂.1
  rcases hzt.2.eq_or_lt with heq|hlt
  · subst z
    refine h.bends_limit hw t X hk.le hz' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds hcut),
      mem_nhdsWithin_of_mem_nhds (le_mem_nhds hfirst),self_mem_nhdsWithin] with w h₁ h₂ h₃
    have h₄ : w < endTime := h₃
    exact hlate w ⟨h₂,h₄.le.trans hz'.2⟩ ⟨h₁,h₄⟩
  exact hlate z hz' ⟨hpost,hlt⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include hw in
theorem full_force (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (p : Fit N M θ) (ht : y ≤ -β*M) (hm : MovingProbes m)
    (hn : Wide N) (he : Cubic.Feed.Early β M) (hσ : 0 ≤ σ) (hR : 0 ≤ R)
    (hN : 320*R ≤ Tangent.Origin.root N)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hK : traceBudget C R U ≤ K)
    (hb : radiusTime y*‖Cubic.Feed.B law₀ (h.records s₀ X j y) 0‖ ≤ endMass N σ C y (endTime))
    (hz : ∀ k, Low k → ‖Cubic.Feed.Z law₀ (h.records s₀ X j y) k -
        Cubic.Feed.Z law₀ (h.records s₀ X j y) 0‖ ≤ meanSize (η))
    (hr : Cubic.Feed.Reflected law₀ (Readout.reference h.data) y (h.records s₀ X j y))
    (hc : Cubic.Feed.Directions law₀ (Readout.reference h.data) y (h.records s₀ X j y)
      0 (endSlope 1 N σ r (endTime) y 0 + 2048*(U/N)*‖h.kineticTrace s₀ X j y‖)) :
    ‖h.kineticForce s₀ X j y‖ ≤ endSlope K N σ r (endTime) y ‖h.kineticTrace s₀ X j y‖ := by
  have hp := zero_lt_one.trans_le hn.1
  have hs := (he.small _ ht).trans (one_div_le_one_div_of_le hp p.low)
  have hs' := hs.trans ((div_le_one hp).mpr hn.1)
  have hd : Cubic.Feed.Diagonal law₀ y (h.records s₀ X j y) (meanSize (η))
      (endMass N σ C y (endTime)) := ⟨h.ordinary_mass s₀ X hj hy hi hx p hR hN,hz,hb⟩
  have hf := Cubic.Feed.series_of_active (h.active hj hy) (h.safe_meas hj)
    (h.finite_jet hw hj (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hj hy)
  exact (hf.without_reference hs' (by unfold endSlope; positivity) hd hc hr
    (fun _ hk => hd.sharp hs (hn.small_mean.trans (by norm_num))
      (h.ordinary_sharp s₀ X hj hy hi hx p hR) hk (Readout.reference h.data))).trans
        (hn.force_price ht hC hσ hR hU hK (norm_nonneg _))


include hw in
theorem PathProbes.trace_rate
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hm : MovingProbes m)
    (hn₀ : Wide N)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hC : 0 ≤ C) (hc : g.TerminalControl x e (C*σ))
    (q₁ : g.Shot (endTime)) (hl : BackLaw W φ m B f d₀ M) (fr : g.FreeLevel x)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (hz : WholeModes W φ m B J R N) 
    (hU : 0 ≤ U) (hK : traceBudget C R U ≤ K)
    (hbend : h.Curved e (Tangent.Radii.radius N M θ 0) N σ U) :
    h.TraceRate e (Tangent.Radii.radius N M θ 0) N σ K := by
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hm₀ := d.damped_mass hw p hn hb hi hx he hs hm hn₀ hR hN hC hc q₁ hl fr hg' hsp
  intro n hn' u hu hzt
  obtain ⟨hk,_⟩ := duo_face g hr ht hn'.2
  obtain ⟨hm₁,hm₂⟩ := hz p hi hx h t X hk hu
  exact h.full_force hw t X hk.le hu hi hx p hzt.2 hm hn₀ he₁ hs.le hR hN
    hC hU hK (hm₀ n hn' u hu hzt) hm₁ hm₂ ((hbend n hn' u hu hzt).directions)

end Room
end Gauge
end Critical.Shield.Method.Vary
