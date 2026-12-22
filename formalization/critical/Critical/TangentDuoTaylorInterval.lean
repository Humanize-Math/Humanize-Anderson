import Critical.TangentDuoTaylorFlow
import Critical.TangentDuoTaylorSwitch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTaylorArcInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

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


open Cubic.Feed (Wide Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}




open TwoLoop.Return.Difference
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem paired_sample (s₀ : ℝ) (X : Bloc) (p : g.Shot y) :
    Cubic.paired law₀ (h.records s₀ X (g.grid.firstFace y) y) = p.pairedSymbol h hw s₀ X := by
  rw [p.records_eq,Shot.pairedSymbol_apply,Cubic.paired]
  refine congrArg Fourth.even (funext fun k => ?_)
  exact p.marginal_spectrum h hw s₀ X k

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_price (hN : 0 < N) (hs : 0 ≤ σ)
    (hM : M ≤ 2*N) (hj : j ≤ g.grid.k) (i : ℕ) :
    σ + ((Finset.Ico i j).card:ℝ)*(σ/N) ≤ (1+2*q.setup.loss.K)*σ := by
  have hc : ((Finset.Ico i j).card:ℝ) ≤ q.setup.loss.K*M := by
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hj)).trans g.grid.count
  have hk : 0 ≤ q.setup.loss.K :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hc) g.pos
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left hM hk)) (div_nonneg hs hN.le))).trans_eq
    (by field_simp; ring)

variable {h}

/- Two moving endpoints on the actual mesh, including the final radius.
The frequency test is charged at the right endpoint throughout. -/
include hw in
theorem PathProbes.fourth {s₀ : ℝ}
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (fr : g.FreeLevel x) (he : EvidenceLift W φ m B J R f d₀ N)
    (hs : 0 < σ) (hm : MovingProbes m) (hn₀ : Wide N)
    (hl : WarmSwitchLaw W φ m B f d₀ M)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (hbase : 0 < s₀) (h₀ : g.Shot r) (h₁ : g.Shot y)
    (hr : Real.log (Tangent.Radii.radius N M θ 0) ≤ r)
    (hry : r ≤ y) (hy : y ≤ endTime) :
    let X := readingVelocity s₀ x.2.1 e
    Fourth.Thermal.Estimate (radiusTime y)
      (h₁.pairedSymbol h hw s₀ X - h₀.pairedSymbol h hw s₀ X)
      (radiusTime y*((1+2*q.setup.loss.K)*σ)) := by
  intro X
  let t := Tangent.Radii.radius N M θ 0
  let Y := fun l z => Cubic.paired law₀ (h.records s₀ X l z)
  let V := fun l z => Cubic.force law₀ (Readout.reference h.data) z (h.records s₀ X l z)
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward s₀ x.2.1 X = (0,e,0) := reading_forward hbase hg e
  have hL : g.grid.firstFace (Real.log t) ≤ g.grid.firstFace r := g.grid.first_le (hr.trans h₀.arc.2)
  have hT : g.grid.logPoint g.grid.k = endTime := final_radius (g.sample 0)
  have hU : g.grid.firstFace y ≤ g.grid.firstFace (endTime) :=
    g.grid.first_le (hy.trans (g.grid.first_spec (by
      rw [← hT]
      exact g.grid.logPoint_mono (Nat.zero_le _)) hT.ge).2.2)
  rw [← h.paired_sample hw s₀ X h₁,← h.paired_sample hw s₀ X h₀]
  refine Cubic.mesh_fourth (U:=Y) (V:=V) g.grid.logPoint_mono h₀.arc h₁.arc hry
    (g.grid.first_le (hry.trans h₁.arc.2)) hs.le (div_nonneg hs.le (zero_le_one.trans hn₀.1))
    (sweep_price (zero_lt_one.trans_le hn₀.1) hs.le p.high h₁.bound _) ?_ ?_
  · intro l hl' z hz hz'
    have hh := hl'.2.trans h₁.bound
    refine ⟨?_,?_⟩
    · exact (h.active hh hz).paired_deriv (h.safe_meas hh)
        (h.finite_jet hw hh (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hh hz)
    intro hz₀
    have hz₁ := hz₀.trans_le hy
    have hh' : l < g.grid.k := lt_of_not_ge fun hnlt =>
      not_le_of_gt hz₁ (hT.ge.trans ((g.grid.logPoint_mono hnlt).trans hz.1))
    have hz₂ := hr.trans hz'.1
    refine h.warm_pressure hw hm hh'.le hz hn₀ hs.le
      (he p hi hx h hw hs.le s₀ X hh' hz ((duo_start p hn).trans hz₂) hz₁ ?_)
    rw [hv]
    exact d.1 l ⟨hL.trans hl'.1,hl'.2.trans hU⟩ hh' hz ⟨hz₂,hz₁⟩
  intro l hl'
  have hj : l < g.grid.k := hl'.2.trans_le h₁.bound
  have hc := hl (t:=s₀) h X hi hx fr h₁ hy hg' hn₀.1 p.low hs.le
    (by rw [hv]; exact hsp) hl'.2 hj
  rw [hv] at hc
  exact (hc (d.2 l ⟨hL.trans hl'.1,hl'.2.trans_le hU⟩ hj)).fourth

end Room
end Gauge
end Critical.Shield.Method.Vary

