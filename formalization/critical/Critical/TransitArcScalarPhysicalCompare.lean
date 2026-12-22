import Critical.TransitArcScalarThirdTerms
import Critical.TransitArcScalarDiagrams
import Critical.TransitArcScalarTracked

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcComparePhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Cubic.Feed.Scalar (ThirdSpeed cycles_actual third_speed)




open Cubic.Feed (triangle variation)
open Cubic.Feed.Scalar (SplitSpeed ThirdChanges third_changes ordinary_initial)


open Cubic.Feed.Scalar (Comparison Size NearHeat)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem near_heat (h : g.Room (-M,x,0)) (_hN : Wide N)
    (hx : ‖kinetic x‖ ≤ Tangent.Origin.root N/N) :
    NearHeat (Readout.reference h.data) (4*Tangent.Origin.root N/N) := by
  intro k
  have he : h.data.G = G x := (values h.pos x h.inside).2.2
  change |Modes.matrixSymbol h.data.G k - massiveFrequency 1 k| ≤ _
  rw [he,mul_div_assoc]
  exact (Trajectory.Body.cube x hx).bound ((norm_nonneg _).trans hx) k

theorem PathProbes.comparison (w : ThirdWindows W φ m B J R f d₀ N)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r) (hj : J ≤ Tangent.Origin.root N)
    (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (hg' : ‖(b r).2.1‖ ≤ 1)
    (hsp : ‖((0:ℝ),arcDirection b r l (σ • L),(0:State))‖ ≤ Real.exp (7*M)*σ)
    (hy : y ≤ -(2*β)*M) (he₁ : Cubic.Feed.Early β M)
    (ha : TurnPrices W φ m B J R f d₀ N)
    (hu : TurnLaw W φ m B f d₀ M) (hf : 0 < f)
    (he : EvidenceLift W φ m B J R f d₀ N)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let z := Real.log t
    let i := g.grid.firstFace z
    let j := g.grid.firstFace y
    let X := readingVelocity t (b r).2.1 (arcDirection b r l (σ • L))
    let V := h.records t X
    Comparison law₀ V g.grid.logPoint i j N σ z y f ∧
    Cubic.Feed.Each g.grid.logPoint i j z y (fun n t' => ∀ k,
      SplitSpeed law₀ (Readout.reference h.data) (V n) N σ z t' k) := by
  intro h t z i j X V
  have hp := g.scheduled p hb (Nat.zero_le _)
  have hz : -M ≤ z := duo_start p hn
  have ht : z < endTime := hstart.trans_lt hy'
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq (values h.pos (b r) h.inside).2.1
  have hv : forward t (b r).2.1 X = (0,arcDirection b r l (σ • L),0) :=
    reading_forward (p.pos (Nat.zero_le _)) hg _
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hij := g.grid.first_le (hstart.trans q₀.arc.2)
  obtain ⟨hl₀,hr₀,h₃⟩ := d.third_terms w p hi hx fr hs hL hl hm hj hn hb q₀ q₁ hstart hy' hg' hsp
  obtain ⟨hc,hch⟩ := d.changes fr.around p hn hb hi hx hs hy q₀ w.wide ha hu fr hf hg' hsp he₁ q₁
  refine ⟨⟨w.wide,hs,w.tiny,hc,g.grid.logPoint_mono,hp.arc,q₀.arc,hij,hstart,hl₀,hr₀,
    ?_,hch,fun k => (h₃ k).1⟩,fun n hₙ v hv hw k => (h₃ k).2 n hₙ v hv hw⟩
  intro n hₙ v h₀ h₁
  obtain ⟨hl',_⟩ := duo_face g hz ht (hₙ.2.trans hk)
  have hu₀ : h.DuoProbe hl'.le h₀ (forward t (b r).2.1 X) N σ f d₀ := by
    rw [hv]
    exact d.1 n ⟨hₙ.1,hₙ.2.trans hk⟩ hl' h₀ ⟨h₁.1,h₁.2.trans_lt hy'⟩
  have hv₀ := he p hi hx h fr.around hs.le t X hl' h₀ (hz.trans h₁.1) (h₁.2.trans_lt hy') hu₀
  refine ⟨hv₀.base_bound w.wide,?_⟩
  obtain ⟨U,hU,hV,hC,_⟩ := hv₀
  exact Cubic.Feed.Scalar.small hC hU hV w.wide hs

end Room
end Gauge
end Critical.Shield.Method.Vary
