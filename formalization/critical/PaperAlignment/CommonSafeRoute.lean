import Critical.TransitArcScalarScaledPath
import Critical.TransitArcScalarStart
import PaperAlignment.CommonSafePath
import PaperAlignment.CommonSafeRotation
import Critical.TransitArcScalarSolve
import Critical.SpatialRestartOrbitMark
import Critical.TangentDuoCombine
import Critical.TransitArcScalarPrefixLate
import PaperAlignment.CommonSafeRotating

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeScaledInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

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


open Cubic.Warm
open Cubic.Feed (duoScale Wide ZeroTest tangentSize)
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {U : (ℕ → Ω) → Op} {p₀ : Shot.MotionData g U} {c₀ d₀ f : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual


variable {h} {e : State}
local notation "endTime" => -β*M

def SafeIntegratedPath (h : g.Room (-M,x,0)) (e : State) (s₀ y N σ : ℝ) : Prop :=
  let r := Real.log s₀
  let V := h.records s₀ (readingVelocity s₀ x.2.1 e)
  Cubic.Feed.Scalar.SafeIntegrated law₀ V (Readout.reference h.data) g.grid.logPoint
    (g.grid.firstFace r) (g.grid.firstFace y) N σ r y

open Cubic.Feed.Scalar (Comparison NormalizedAt SafeIntegrated)
theorem PathProbes.safe_scaled (w : ThirdWindows W φ m B J R f d₀ N)
    (hk : 1 ≤ K) (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r) (hj : J ≤ Tangent.Origin.root N)
    (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (hg' : ‖(b r).2.1‖ ≤ 1)
    (hsp : ‖((0:ℝ),arcDirection b r l (σ • L),(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M)
    (ha : TurnPrices W φ m B J R f d₀ N)
    (hu : TurnLaw W φ m B f d₀ M) (hf : 0 < f)
    (he : EvidenceLift W φ m B J R f d₀ N)
    (hlift : MeanLift W φ m B J R f d₀ N)
    (hc : BackLaw W φ m B f d₀ M)
    (hz : AllModes W φ m B J R N) (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hC : 0 ≤ C) (hC' : C ≤ Tangent.Origin.root N)
    (hterm : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ))
    (hcut : y ≤ endTime-(3/5)*Real.log N)
    (htilt : TiltLift W φ m B J R f d₀ N)
    (hcost : Cubic.Feed.Scalar.Drift.price ≤ Tangent.Origin.root N)
    (hsmall : ‖kinetic (b r)‖ ≤ 1/Tangent.Origin.root N^50)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let z := Real.log t
    let i := g.grid.firstFace z
    let e := arcDirection b r l (σ • L)
    let X := readingVelocity t (b r).2.1 e
    let V := h.records t X
    ScalarStart W φ m B J N →
    h.TraceBound e t N σ K →
    ∀ η ≥ K*σ, Comparison law₀ V g.grid.logPoint i (g.grid.firstFace y) N η z y f ∧
      (NormalizedAt law₀ V g.grid.logPoint i (g.grid.firstFace y) N η z y 75 →
        SafeIntegrated law₀ V (Readout.reference h.data) g.grid.logPoint
          i (g.grid.firstFace y) N η z y) := by
  intro h t z i e X V hstart₀ hbound η hη
  let D := η/σ
  have heq : D*σ = η := div_mul_cancel₀ _ hs.ne'
  have hk₀ : K ≤ D := (le_div_iff₀ hs).mpr hη
  have hD := hk.trans hk₀
  rw [← heq]
  have h₀ := hstart₀ p hi hx fr hs hL hl hm D hD
  have hs₀ : σ ≤ D*σ := le_mul_of_one_le_left hs.le hD
  have dd := d.mono (zero_lt_one.trans p.positive) hs₀
  have hd := hsp.trans (mul_le_mul_of_nonneg_left hs₀ (Real.exp_pos _).le)
  have ht := hterm.mono (mul_le_mul_of_nonneg_left hs₀ hC)
  have hcmp := d.scaled_comparison w hD p hi hx fr hs hL hl hm hj hn hb q₀ q₁ hstart hy'
    hg' hsp he₁ ha hu hf he
  refine ⟨hcmp.1,fun hv => ?_⟩
  refine dd.safe_integrated fr.around w p hn hb hi hx q₀ q₁ hstart hy' fr hg' (hs.trans_le hs₀) hd
    he₁ he hlift ha hu hc hz hR hN hC hC' ht hcut htilt hcost hsmall h₀ ?_ hv hcmp
  intro n hn' v hv hv'
  exact hbound.increase hs.le hk₀ n ⟨hn'.1,hn'.2.trans (g.grid.first_le (hy'.le.trans q₁.arc.2))⟩ v hv
    ⟨hv'.1,hv'.2.trans hy'.le⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeStartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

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

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M

variable {U : ℝ} {hb : β ≤ 1/100000000}


theorem ScalarWindow.safe_start (w : ScalarWindow W φ m B J R f d₀ C N M hb)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r)
    (hterm : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ))
    (hp : PairModes W φ m B J R N U)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let z := Real.log t
    let i := g.grid.firstFace z
    let e := arcDirection b r l (σ • L)
    let X := readingVelocity t (b r).2.1 e
    let V := h.records t X
    let y₀ := endTime-(3/5)*Real.log N
    Cubic.Feed.Scalar.SafeStart law₀ V g.grid.logPoint i (g.grid.firstFace y₀)
      N σ z y₀ (endTime) U (320*R) := by
  intro h t z i e X V y₀
  obtain ⟨q₁,q₂,hstart,hy',_⟩ := w.range p g
  have hh := w.path
  have hh₀ : h.data.g = (b r).2.1 := (values h.pos (b r) h.inside).2.1
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq hh₀
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    have hu := (h.plate_strength (plate_at_base hx) p).2.1
    rw [hh₀] at hu
    have hu' := hu.trans ((div_le_one g.pos).mpr (by linarith only [w.large]))
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hu',sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed p hm hs hL hl (w.mass.trans he') (w.large.trans he')
  have hz : -M ≤ z := duo_start p w.regular
  have hj := g.grid.first_le (hy'.le.trans q₁.arc.2)
  refine ⟨rfl,?_,?_,?_⟩
  · have hy : y₀ < endTime := hy'
    linarith only [hy,hz,p.high,mul_pos q.beta g.pos,zero_lt_one.trans p.positive]
  · have h₀ := d.first_mass fr.around p w.regular hb hi hx hh.evidence hs hh.moving w.third.wide
      w.right w.nonnegative w.height (hterm.mono (mul_le_mul_of_nonneg_right w.terminal hs.le))
      q₁ hh.back fr hg' hsp
    have h₁ := (hh.scalar hi hx fr p).start_mark (μ:=t^2*e.1) w.third.wide hs hL hl
      (Board.coupling_band p hx) h₀
    change |Cubic.Feed.Scalar.mark law₀ (h.records t X (g.grid.firstFace z) z) σ| ≤ _
    rw [((g.scheduled p hb (Nat.zero_le _)).scalar_start h fr.around t σ X).2]
    exact h₁
  intro n hn' v hv _
  obtain ⟨hh₀,_⟩ := duo_face g hz (hstart.trans_lt hy') (hn'.2.trans hj)
  have he := Cubic.Feed.Scalar.real_mean (V:=V n v) (h.records_real fr.around hh₀.le t X v)
    (LoopReflection.real_tangent h fr.around hh₀.le hv t X)
  exact ⟨he,hp.zero p hi hx h t X hh₀ hv,h.ordinary_sharp t X hh₀.le hv hi hx p w.nonnegative⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafePrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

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

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M






open Cubic.Feed.Scalar (tailFactor)
variable {U z : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem SafeIntegratedPath.prefix_errors {s₀ z : ℝ} (h₀ : h.SafeIntegratedPath e s₀ y N (K*σ))
    (p : Fit N M θ) (q₀ : g.Shot y) (hn : Wide N) (hs : 0 < σ) (hk : 0 < K)
    (he : Cubic.Feed.Early β M) (hfix : Meter.Trace.SafeFixedWindow N)
    (ha : ‖kinetic x‖ ≤ Meter.radius) (hsmall : ‖kinetic x‖ ≤ 1/H₀^50)
    (hfirst : z ≤ -(2*β)*M) (hz : z ≤ y-Real.log N) (hd : h.NearAxis e L s₀ z N σ) :
    h.VariableErrors e L s₀ z N σ K := by
  have hj := g.grid.first_le ((hz.trans (sub_le_self y (Real.log_nonneg hn.1))).trans q₀.arc.2)
  unfold SafeIntegratedPath at h₀
  refine h₀.rotating hn hs hk hj hz hfix ha hsmall ?_ hd
  intro t ht
  have hh := he.small (t/2) (by linarith only [ht,hfirst])
  rw [radiusTime,Real.sqrt_sq (Real.exp_pos _).le]
  rw [radiusTime,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(t/2)=t by push_cast; ring] at hh
  exact hh.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hn.1) p.low)

open Cubic.Feed.Scalar (SafeIntegrated real_mean)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include hw in
theorem safe_late_bulk
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hN : Wide N) (hs : 0 < σ)
    (hK : 0 ≤ K) (hp : PairModes W φ m B J R N K)
    (hcut : y = endTime-(3/5)*Real.log N) (q₀ : g.Shot y) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let X := readingVelocity t x.2.1 e
    let V := h.records t X
    Cubic.Feed.Scalar.SafeIntegrated law₀ V (Readout.reference h.data) g.grid.logPoint i j N σ r y →
    h.LateBulk e t N σ (12+2*K) := by
  intro t r i j X V hh
  let r₀ := -(2*β)*M
  have hr : r ≤ r₀ := (first_early p).trans (by
    unfold r₀; linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have ht : r₀ < endTime := by unfold r₀; linarith only [mul_pos q.beta g.pos]
  have hi₀ := g.grid.first_le (hr.trans (g.strip_shot ((duo_start p hn).trans hr) ht.le).arc.2)
  intro n hn' z hz hu hc
  have hz' : z < y := hc.trans_eq hcut.symm
  have hj : n ≤ j := by
    apply le_of_not_gt
    intro hle
    have hg := g.grid.logPoint_mono (show j+1 ≤ n from hle)
    exact (not_le.mpr hz') (q₀.arc.2.trans (hg.trans hz.1))
  have hl := (duo_face g (duo_start p hn) (hr.trans_lt ht) hn'.2).1
  have h₀ : n ∈ Icc i j := ⟨hi₀.trans hn'.1,hj⟩
  have h₁ : z ∈ Icc r y := ⟨hr.trans hu.1,hz'.le⟩
  have hreal := real_mean (V:=V n z) (h.records_real hw hl.le t X z)
    (LoopReflection.real_tangent h hw hl.le hz t X)
  exact (hh.mass n h₀ z hz h₁).bulk hN hs (hh.directions.small n h₀ z hz h₁)
    hK hr hcut.ge hz'.le hreal (hp.zero p hi hx h t X hl hz) (hh.tracked n h₀ z hz h₁)

include hw in
theorem PathProbes.safe_prefix_and_late
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (w : ThirdWindows W φ m B J R f d₀ N)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (q₁ : g.Shot (endTime))
    (fr : g.FreeLevel x) (hg' : ‖x.2.1‖ ≤ 1) (hs : 0 < σ)
    (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (he : EvidenceLift W φ m B J R f d₀ N)
    (hc : BackLaw W φ m B f d₀ M)
    (hR : 0 ≤ R) (hN : 320*R ≤ H₀)
    (hC : 0 ≤ C) (hterm : g.TerminalControl x e (C*σ))
    (hU : 0 ≤ U) (hp : PairModes W φ m B J R N U)
    (hk : 1 ≤ K) (hcut : y = endTime-(3/5)*Real.log N) (q₀ : g.Shot y)
    (hfix : Meter.Trace.SafeFixedWindow N)
    (ha : ‖kinetic x‖ ≤ Meter.radius) (hsmall : ‖kinetic x‖ ≤ 1/H₀^50)
    (hfirst : z ≤ -(2*β)*M) (hz : z ≤ y-Real.log N)
    (hd : h.NearAxis e L (Tangent.Radii.radius N M θ 0) z N σ)
    (hi₀ : h.SafeIntegratedPath e (Tangent.Radii.radius N M θ 0) y N (K*σ)) :
    h.VariableErrors e L (Tangent.Radii.radius N M θ 0) z N σ K ∧
    h.LateResponse e (Tangent.Radii.radius N M θ 0) N σ (K*tailPrice C U R) := by
  have hs₀ : σ ≤ K*σ := le_mul_of_one_le_left hs.le hk
  have hn₀ := zero_lt_one.trans p.positive
  have dd := d.mono hn₀ hs₀
  have hb₀ := hsp.trans (mul_le_mul_of_nonneg_left hs₀ (Real.exp_pos _).le)
  have ht := hterm.mono (mul_le_mul_of_nonneg_left hs₀ hC)
  have hbulk := h.safe_late_bulk hw p hn hb hi hx w.wide (hs.trans_le hs₀) hU hp hcut q₀ hi₀
  have hl : h.LateResponse e (Tangent.Radii.radius N M θ 0) N (K*σ) (tailPrice C U R) :=
    dd.late_response hw w p hn hb hi hx q₁ fr hg' (hs.trans_le hs₀) hb₀ he₁ he hc
      hR hN hC ht hU hp hbulk (le_max_left _ _) (le_max_right _ _)
  exact ⟨hi₀.prefix_errors p q₀ w.wide hs (zero_lt_one.trans_le hk) he₁ hfix ha hsmall hfirst hz hd,
    hl.restore hs hk hn₀ (tailPrice_nonneg hC hU hR)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeSolveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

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

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M

variable {U : ℝ} {hb : β ≤ 1/100000000}


theorem ScalarWindow.safe_solve (w : ScalarWindow W φ m B J R f d₀ C N M hb)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r)
    (hterm : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ))
    (hkin : ‖kinetic (b r)‖ ≤ Meter.radius) (hsmall : ‖kinetic (b r)‖ ≤ 1/H₀^50)
    (hfix : Meter.Trace.SafeFixedWindow N)
    (hprice : Cubic.Feed.endPrice (tailPrice C U R) 2000000 ≤ H₀)
    (hz : AllModes W φ m B J R N) (hU : 0 ≤ U) (hp : PairModes W φ m B J R N U)
    (hk : 1 ≤ K) (q₀ : g.Shot y) (hy : y ≤ -(2*β)*M) (hy₀ : -M/100 ≤ y)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let e := arcDirection b r l (σ • L)
    ScalarStart W φ m B J N →
    h.TraceBound e t N σ K →
    h.RotatingRemainders e L t y N σ K 106 ∧
    h.LateResponse e t N σ (K*tailPrice C U R) := by
  intro h t e h₀ hbound
  obtain ⟨q₁,q₂,hstart,hy',hcut⟩ := w.range p g
  have hh := w.path
  have hj : J ≤ H₀ := by linarith only [w.positive,w.speed]
  have hh₀ : h.data.g = (b r).2.1 := (values h.pos (b r) h.inside).2.1
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq hh₀
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    have hu := (h.plate_strength (plate_at_base hx) p).2.1
    rw [hh₀] at hu
    have hu' := hu.trans ((div_le_one g.pos).mpr (by linarith only [w.large]))
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hu',sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed p hm hs hL hl (w.mass.trans he') (w.large.trans he')
  have hi₀ := w.safe_start p hi hx fr hs hL hl hm hterm hp d
  have hi₁ := hi₀.increase hs (le_mul_of_one_le_left hs.le hk)
  have hsc := d.safe_scaled w.third hk p hi hx fr hs hL hl hm hj w.regular hb q₂ q₁ hstart hy'
    hg' hsp w.left hh.turn hh.law w.step hh.evidence w.mean hh.back hz w.nonnegative w.height
    w.cost w.cap hterm le_rfl w.tilt w.price hsmall h₀ hbound
  have hmid := Cubic.Feed.Scalar.safe_bootstrap hi₁ hU
    (tailPrice_nonneg w.cost hU w.nonnegative) (le_max_left _ _) hprice hsc
  have ht : y ≤ 0 := by linarith only [hy,mul_pos q.beta g.pos]
  have hd : h.NearAxis e L t y N σ := d.axis (hu:=hb) p hh.back hi hx fr q₀ hy hs hL hm hl hh.origin
    hh.moving w.third.wide w.left hh.masses hy₀ ht w.positive w.speed hh.ordinary w.right
    w.nonnegative w.height (hterm.mono (mul_le_mul_of_nonneg_right w.terminal hs.le))
    hh.reflected hh.evidence hh.fold hh.angle w.regular hh.turn hh.law w.step hg' hsp
  exact d.safe_prefix_and_late fr.around w.third p w.regular hb hi hx q₁ fr hg' hs hsp w.left hh.evidence
    hh.back w.nonnegative w.height w.cost hterm hU hp hk rfl q₂ hfix hkin hsmall hy (hy.trans hcut) hd hmid

end Room
end Gauge
end Critical.Shield.Method.Vary
end
