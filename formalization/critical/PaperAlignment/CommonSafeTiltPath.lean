import Critical.SpatialRestartTiltPath
import PaperAlignment.CommonSafeTiltRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeTiltPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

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


open Cubic.Ordered (Jumps Tiny basic marked Improved)



open Cubic.Feed.Scalar
open scoped ComplexConjugate


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem safe_near_heat (h : g.Room (-M,x,0)) (_hN : Wide N)
    (hx : ‖kinetic x‖ ≤ 1/Tangent.Origin.root N^50) :
    NearHeat (Readout.reference h.data) (4/Tangent.Origin.root N^50) := by
  intro k
  have he : h.data.G = G x := (values h.pos x h.inside).2.2
  change |Modes.matrixSymbol h.data.G k - massiveFrequency 1 k| ≤ _
  rw [he,show (4:ℝ)/Tangent.Origin.root N^50 = 4*(1/Tangent.Origin.root N^50) by ring]
  exact (Trajectory.Body.cube x hx).bound ((norm_nonneg _).trans hx) k

include hw in
theorem PathProbes.safe_pair_rows
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (w : ThirdWindows W φ m B J R f d₀ N)
    (htilt : TiltLift W φ m B J R f d₀ N)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hs : 0 < σ) (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (fr : g.FreeLevel x) (hg' : ‖x.2.1‖ ≤ 1)
    (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (hsmall : ‖kinetic x‖ ≤ 1/Tangent.Origin.root N^50) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let V := h.records t (readingVelocity t x.2.1 e)
    Tilt.Initial law₀ (V i r) N σ (radiusTime r) →
    ∀ n ∈ Icc i j, ∀ v ∈ g.grid.arc n, v ∈ Icc r y → ∀ L,
      ‖L‖ ≤ 1 → Cubic.Feed.Each g.grid.logPoint i n r v
        (fun l z => MeanSlice law₀ (V l z) N σ r v z L) →
      PairReadings law₀ (V n v) N σ r v L := by
  intro t r i j V h₀ n hn' v hv hv' L hL hmean
  let X := readingVelocity t x.2.1 e
  have hp := zero_lt_one.trans p.positive
  have hr : -M ≤ r := duo_start p hn
  have ht : r < endTime := hstart.trans_lt hy'
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have he : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hc : ((Finset.Ico i n).card:ℝ) ≤ N^2/8 := by
    rw [Nat.card_Ico]
    have h₃ := (Nat.cast_le.mpr ((Nat.sub_le n i).trans (hn'.2.trans q₀.bound))).trans g.grid.count
    refine h₃.trans ?_
    linarith only [mul_le_mul_of_nonneg_right w.count g.pos.le,
      mul_le_mul_of_nonneg_left p.high hp.le,sq_nonneg N]
  have hface (l : ℕ) (hl : l ≤ n) : l < g.grid.k :=
    (duo_face g hr ht (hl.trans (hn'.2.trans hk))).1
  have ha : Tilt.Along law₀ V g.grid.logPoint (Readout.reference h.data) i n f N σ r v L := by
    refine ⟨?_,?_,hmean,?_,h₀,?_⟩
    · intro l hl z hz _
      exact h.tilt_path_rate hw w.moving t X (hface l hl.2).le hz
    · intro l hl z hz hz'
      exact d.tiers hw p hn hb hi hx w.lift w.moving w.wide hs q₀ q₁ hstart hy'
        w.tiny w.count w.turns fr hg' hsp l ⟨hl.1,hl.2.trans hn'.2⟩ z hz
        ⟨hz'.1,hz'.2.trans hv'.2⟩
    · intro l hl z hz hz'
      have h₄ : z < endTime := ((hz'.2.trans hv'.2).trans_lt hy')
      refine htilt p hi hx h hw hs.le t X (hface l hl.2) hz (hr.trans hz'.1) h₄ ?_
      rw [he]
      exact d.1 l ⟨hl.1,hl.2.trans (hn'.2.trans hk)⟩ (hface l hl.2) hz ⟨hz'.1,h₄⟩
    intro k l
    obtain ⟨h₁,h₂⟩ := d.ordered_jumps p hn hb hi hx w.turns fr hg' hs.le hsp q₀ q₁ hstart hy'
      (by decide : 1 ≤ Fintype.card (Fin 2)) (by decide) k l
    exact ⟨fun l hl => h₁ l (Finset.Ico_subset_Ico le_rfl hn'.2 hl),
      fun l hl => h₂ l (Finset.Ico_subset_Ico le_rfl hn'.2 hl)⟩
  obtain ⟨h₁,h₂,_⟩ := Tilt.start_le w.wide hv'.1
  obtain ⟨b,hb₀,hb₁,hb₂,hb₃⟩ := Tilt.locate (tick:=g.grid.logPoint) hn'.1
    (g.scheduled p hb (Nat.zero_le _)).arc h₁ (h₂.trans hv.2)
  obtain ⟨h₄,h₅⟩ := h.tilt_actual hw t X (hface n le_rfl).le hv
  exact ha.safe_read hv'.1 g.grid.logPoint_mono hb₀ hv hb₁ hb₂ hb₃ w.wide hs hL
    (safe_near_heat h w.wide hsmall) w.tiny hc (h.tilt_flip hw t X (hface n le_rfl).le hv) h₄ h₅

end Room
end Gauge
end Critical.Shield.Method.Vary
