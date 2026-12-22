import Critical.TransitArcScalarLongCompare
import Critical.TangentDuoProbeMono
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcCompareScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem scale_direction (hk : 1 ≤ K) (hm : cellMassSpeed M N J σ b r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hL : ‖L‖ ≤ 1) :
    cellMassSpeed M N J (K*σ) b r ∧ |(K*σ)⁻¹*l| ≤ 800/Real.sqrt N ∧
      ‖K⁻¹ • L‖ ≤ 1 ∧ (K*σ) • (K⁻¹ • L) = σ • L := by
  have hp := zero_lt_one.trans_le hk
  have he (z : ℝ) : |K⁻¹*z| ≤ |z| := by
    rw [abs_mul,abs_inv,abs_of_pos hp]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hk)
  constructor
  · unfold cellMassSpeed at hm ⊢
    rw [show (K*σ)⁻¹*deriv (fun u => (b u).1) r*(Real.exp (-M))^2 =
      K⁻¹*(σ⁻¹*deriv (fun u => (b u).1) r*(Real.exp (-M))^2) by rw [mul_inv_rev];ring]
    exact (he _).trans_lt hm
  refine ⟨?_,?_,?_⟩
  · rw [mul_inv_rev,mul_comm σ⁻¹,mul_assoc]
    exact (he _).trans hl
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ K⁻¹)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hk)).trans hL
  rw [smul_smul,mul_comm K σ,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]

theorem PathProbes.scaled_comparison (w : ThirdWindows W φ m B J R f d₀ N)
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
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let z := Real.log t
    let i := g.grid.firstFace z
    let j := g.grid.firstFace y
    let X := readingVelocity t (b r).2.1 (arcDirection b r l (σ • L))
    let V := h.records t X
    Comparison law₀ V g.grid.logPoint i j N (K*σ) z y f ∧
    Cubic.Feed.Each g.grid.logPoint i j z y (fun n t' => ∀ k,
      SplitSpeed law₀ (Readout.reference h.data) (V n) N (K*σ) z t' k) := by
  have hs₀ := mul_le_mul_of_nonneg_right hk hs.le
  rw [one_mul] at hs₀
  have dd := d.mono (zero_lt_one.trans p.positive) hs₀
  have hd := hsp.trans (mul_le_mul_of_nonneg_left hs₀ (Real.exp_pos _).le)
  obtain ⟨hm₀,hl₀,hL₀,heq⟩ := scale_direction hk hm hl hL
  rw [← heq] at hd dd ⊢
  exact dd.long_comparison w p hi hx fr (hs.trans_le hs₀) hL₀ hl₀ hm₀ hj hn hb q₀ q₁ hstart hy'
    hg' hd he₁ ha hu hf he

end Room
end Gauge
end Critical.Shield.Method.Vary
