import Critical.TangentDuoRouteTerm
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ K₀ : ℝ}

open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal


open Cubic.Feed (duoScale)


theorem price_gain (U : ℝ) :
    ∀ᶠ N in atTop, 32*U*N^(1/50:ℝ) ≤ Real.sqrt N := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 12/25 by norm_num)).eventually
      (eventually_ge_atTop (32*U))] with N hn h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N^(1/50:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hn,Real.sqrt_eq_rpow]
  norm_num

theorem RouteBalance.scaled_price {Q U W D G : ℝ} (h : RouteBalance N θ U)
    (ht : 0 ≤ θ) (hu : θ ≤ 1/5000) (hm : N ≤ M) (hm' : M ≤ 2*N)
    (hg : 0 < G) (hg' : 2 ≤ N*G^2) (hs : 0 < σ)
    (hQ : 8 ≤ Q) (hgain : 32*U*N^(1/50:ℝ) ≤ Real.sqrt N)
    (hd : D ≤ Q*σ) (hw : |W/σ| ≤ U/N) :
    flatPropagation M θ G D W + 3*reserve M (duoScale N σ) ≤ Q*σ/8 := by
  have hn : 1 ≤ N := by linarith only [h.positive]
  have hn' := zero_lt_one.trans_le hn
  have hm₁ := hn.trans hm
  have hm₀ := hn'.trans_le hm
  have hv : 1024 ≤ M^θ := h.factor.trans (Real.rpow_le_rpow hn'.le hm ht)
  let b := M^θ
  have hb : 1024 ≤ b := hv
  have hb₀ : 0 < b := by linarith only [hb]
  have hQ₀ : 0 < Q := by linarith only [hQ]
  have hp : b^(1/8:ℝ) ≤ b/32 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [hb] : 1 ≤ b)
      (by norm_num : (1:ℝ)/8 ≤ 1/2)).trans ?_
    rw [←Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_right hb hb₀.le]⟩
  have hQb : b^(1/8:ℝ) ≤ N^(1/50:ℝ) := by
    have hm₂ : M ≤ N^2 := by nlinarith only [mul_le_mul_of_nonneg_right h.positive hn'.le,hm']
    unfold b
    rw [←Real.rpow_mul hm₀.le]
    refine (Real.rpow_le_rpow hm₀.le hm₂ (by positivity : 0 ≤ θ*(1/8))).trans ?_
    rw [←Real.rpow_natCast_mul hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast;linarith only [hu])
  have h₁ : b^(1/8:ℝ)*(b⁻¹*D) ≤ Q*σ/32 := by
    calc
      _ ≤ b^(1/8:ℝ)*(b⁻¹*(Q*σ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
      _ ≤ b/32*(b⁻¹*(Q*σ)) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by field_simp; ring
  have hgn : 1 ≤ Real.sqrt N * G := by
    have h₁ : (Real.sqrt N * G)^2 = N*G^2 := by rw [mul_pow,Real.sq_sqrt hn'.le]
    nlinarith only [h₁,hg',show 0 ≤ Real.sqrt N * G by positivity]
  have h₂ : b^(1/8:ℝ)*(|W|/G) ≤ Q*σ/32 := by
    have hb' : N^(1/50:ℝ)*(|W|/G) ≤ σ/32 := by
      rw [abs_div,abs_of_pos hs,div_le_div_iff₀ hs hn'] at hw
      have hgi : Real.sqrt N ≤ N*G := by
        simpa only [← mul_assoc,Real.mul_self_sqrt hn'.le,mul_one] using
          mul_le_mul_of_nonneg_left hgn (Real.sqrt_nonneg N)
      rw [←mul_div_assoc,div_le_iff₀ hg]
      apply le_of_mul_le_mul_right _ hn'
      linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ N^(1/50:ℝ)),
        mul_le_mul_of_nonneg_right (hgain.trans hgi) hs.le]
    refine (mul_le_mul_of_nonneg_right hQb (by positivity : 0 ≤ |W|/G)).trans (hb'.trans ?_)
    linarith only [hs,mul_le_mul_of_nonneg_right hQ hs.le]
  have h₃ : reserve M (duoScale N σ) ≤ Q*σ/64 := by
    have hu' : M^(1/5000:ℝ)*M^(-1/8:ℝ)*Tangent.Origin.root N^10 ≤ 1 := by
      unfold Tangent.Origin.root
      rw [←Real.rpow_mul_natCast hn'.le,← Real.rpow_add hm₀]
      refine (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn'.le hm (by norm_num : 0 ≤ (1/100:ℝ)*↑(10:ℕ)))
        (by positivity)).trans ?_
      rw [←Real.rpow_add hm₀]
      exact Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by norm_num)
    unfold reserve duoScale
    linarith only [mul_le_mul_of_nonneg_right hu' hs.le,mul_le_mul_of_nonneg_right hQ hs.le]
  change b^(1/8:ℝ)*(b⁻¹*D+|W|/G) + 3*reserve M (duoScale N σ) ≤ Q*σ/8
  rw [mul_add]
  linarith only [h₁,h₂,h₃,mul_nonneg hQ₀.le hs.le]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformPostedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

theorem post_uniform {Q U σ g : ℝ} (hN : Board.RouteBalance N θ U)
    (ht : 0 ≤ θ) (hu : θ ≤ 1/5000) (hm : N ≤ A) (hm' : A ≤ 2*N)
    (hg : 0 < g) (hg' : 2 ≤ N*g^2) (hs : 0 < σ)
    (hQ : 8 ≤ Q) (hgain : 32*U*N^(1/50:ℝ) ≤ Real.sqrt N)
    (hd : b.terminalRows.D i X ≤ Q*σ) (hw : |b.terminalRows.b i X/σ| ≤ U/N)
    (hr : b.ReturnBounds i X g (duoScale N σ)) (z : Atom) :
    eLpNorm (b.terminalPosted i X z) 128 ((ν₀).restrict (h.safe ((level) (i+1)))) ≤
      ENNReal.ofReal (Q*σ/8) := by
  have hp := ((hr.free z).add (hr.green z) (by decide)).sub (hr.jump z) (by decide)
  have he : b.terminalPosted i X z = fun y =>
      b.returnedRow i X z y + b.transferRow i X z y - b.insertionRow i X z y :=
    funext (b.terminal_posted_eq i X z)
  rw [← he] at hp
  have hb := hp.mono (show _ ≤ Q*σ/8 by
    linarith only [hN.scaled_price ht hu hm hm' hg hg' hs hQ hgain hd hw])
  have hv := (hb.bound (b.terminal_posted_meas i X z)).upper
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hv
  exact hv

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
