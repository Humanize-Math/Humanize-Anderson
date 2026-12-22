import Critical.TangentDuoSuffixStage

/-! The derivative estimate is integrated on each arc. This also treats
the outgoing value at a shared endpoint. No estimate for the normalized
scalar covariance enters the kinetic bound. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSuffixPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


include hw in
theorem PathProbes.trace_control
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hs : 0 < σ) (hm : MovingProbes m)
    (hn₀ : Wide N) (q₁ : g.Shot (endTime))
    (hl : BackLaw W φ m B f d₀ M) (fr : g.FreeLevel x)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (h₀ : let t := Tangent.Radii.radius N M θ 0
      ‖(g.scheduled p hb (Nat.zero_le _)).kineticRow h hw t
          (readingVelocity t x.2.1 e)‖ ≤ A*σ)
    (hdr : h.TraceRate e (Tangent.Radii.radius N M θ 0) N σ K) :
    h.TraceBound e (Tangent.Radii.radius N M θ 0) N σ (Cubic.Feed.endPrice K A) := by
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  let r := Real.log t
  let i := g.grid.firstFace r
  let q₀ := g.scheduled p hb (Nat.zero_le _)
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  obtain ⟨_,hD,h₁,_⟩ := hl
  have hjm : Cubic.jumps g.grid.logPoint (h.kineticTrace t X)
      i (g.grid.firstFace (endTime)) ≤ σ := by
    have hu : driftScale N σ ≤ σ := div_le_self hs.le
      (one_le_pow₀ (by linarith only [hn₀.2.1] : 1 ≤ Tangent.Origin.root N))
    refine le_trans ?_ hu
    refine h₁ h X hi hx fr q₁ le_rfl hg' p.positive.le p.low hs.le ?_ ?_
    · rw [hv]
      exact hsp
    intro n hn hₙ
    rw [hv]
    exact hD h hₙ hw hg' hs.le hsp (d.2 n hn hₙ)
  have hr : -3*N ≤ r := (Real.le_log_iff_exp_le (p.pos (Nat.zero_le _))).mpr p.origin.1
  intro j hj y hy hyt
  have hy₀ : y - r ≤ 3*N := by linarith only [hyt.2,hr,mul_pos q.beta g.pos]
  have hsmall : Cubic.jumps g.grid.logPoint (h.kineticTrace t X) i j ≤ σ := by
    refine le_trans ?_ hjm
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro k hk
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2.trans_le hj.2⟩
  refine Cubic.Feed.end_estimate (Y:=h.kineticTrace t X) (F:=h.kineticForce t X)
    g.grid.logPoint_mono hK (zero_lt_one.trans p.positive) hs.le hA q₀.arc hy hj.1
      hyt.1 hyt.2 hy₀ ?_ ?_ hsmall
  · rw [h.kineticTrace_row hw q₀]
    exact h₀
  intro n hn' z hz hu
  exact ⟨h.kineticTrace_deriv hw hm t X (hn'.2.trans (hj.2.trans q₁.bound)) hz,
    hdr n ⟨hn'.1,hn'.2.trans hj.2⟩ z hz ⟨hu.1,hu.2.trans hyt.2⟩⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem TraceRate.combine
    (hK : 0 ≤ K) (hk : K ≤ U)
    (p : Fit N M θ) (hb : β ≤ 1/100000000) (hn : 100 ≤ Real.log N)
    (hs : 0 ≤ σ)
    (hdr : h.TraceRate e (Tangent.Radii.radius N M θ 0) N σ K)
    (ha : h.LateResponse e (Tangent.Radii.radius N M θ 0) N σ U) :
    h.EndRates e (Tangent.Radii.radius N M θ 0) N σ U := by
  let r := -(2*β)*M
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : Real.log t ≤ r :=
    (first_early p).trans (by unfold r; linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have ht : r < endTime := by unfold r; linarith only [mul_pos q.beta g.pos]
  have hi₀ := g.grid.first_le (hr.trans (g.strip_shot ((duo_start p hn).trans hr) ht.le).arc.2)
  have hp := zero_lt_one.trans p.positive
  intro n hn' z hz hu
  refine ⟨?_,fun hlt => ha n hn' z hz ⟨hu.1,hlt⟩⟩
  refine (hdr n ⟨hi₀.trans hn'.1,hn'.2⟩ z hz ⟨hr.trans hu.1,hu.2⟩).trans ?_
  unfold endSlope
  have hu₁ := hK.trans hk
  gcongr

include hw in
theorem PathProbes.kinetic_path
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
    (hu : 4*C ≤ Tangent.Origin.root N^20) (hlog : 100*Real.log N ≤ N)
    (hA : 0 ≤ A)
    (h₀ : let t := Tangent.Radii.radius N M θ 0
      ‖(g.scheduled p hb (Nat.zero_le _)).kineticRow h hw t
          (readingVelocity t x.2.1 e)‖ ≤ A*σ) :
    let t := Tangent.Radii.radius N M θ 0
    let V := traceBudget C R U
    h.TraceRate e t N σ V ∧ h.TraceBound e t N σ (Cubic.Feed.endPrice V A) := by
  have hc' := d.curved hw p hn hb hi hx he hs hm hn₀ hR hN hC hc q₁ hl fr hg' hsp he₁ hz
    ha hU hp htr htl hf hfold hu hlog
  have hf' := d.trace_rate hw p hn hb hi hx he hs hm hn₀ hR hN hC hc q₁ hl fr hg' hsp he₁ hz
    hU le_rfl hc'
  exact ⟨hf',d.trace_control hw p hb hi hx hs hm hn₀ q₁ hl fr hg' hsp
    (Cubic.Feed.traceBudget_nonneg hC hR hU) hA h₀ hf'⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
