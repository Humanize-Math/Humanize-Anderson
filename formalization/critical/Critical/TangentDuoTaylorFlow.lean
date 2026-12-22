import Critical.TangentDuoCenters
import Critical.TransitArcLoopLimits
import Critical.TangentThermalVariation

noncomputable section
namespace Critical.Tangent.Cubic
open Set
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {D G : ℝ → ℝ} {i j : ℕ} {r t : ℝ}

theorem arc_closed_left {f f' : ℝ → E} (hs : r ≤ t)
    (hf : ∀ x ∈ Icc r t, HasDerivAt f (f' x) x)
    (hd : ∀ x, HasDerivAt D (G x) x) (hb : ∀ x ∈ Ico r t, ‖f' x‖ ≤ G x) :
    ‖f t-f r‖ ≤ D t - D r := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f:=fun x => f x-f r) (f':=f') (B:=fun x => D x-D r) (B':=G)
    ?_ ?_ ?_ ?_ ?_ (right_mem_Icc.mpr hs)
  · exact fun x hx => ((hf x hx).sub_const _).continuousAt.continuousWithinAt
  · exact fun x hx => ((hf x (Ico_subset_Icc_self hx)).sub_const _).hasDerivWithinAt
  · simp
  · exact fun x => (hd x).sub_const _
  · exact hb

theorem mesh_closed_left (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : t ∈ Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j) (hd : ∀ x, HasDerivAt D (G x) x)
    (hf : ∀ l ∈ Icc i j, ∀ x ∈ Icc (tick l) (tick (l+1)), x ∈ Icc r t →
      HasDerivAt (Y l) (F l x) x ∧ (x < t → ‖F l x‖ ≤ G x)) :
    ‖Y j t - Y i r‖ ≤ D t-D r + jumps tick Y i j := by
  induction j, hn using Nat.le_induction generalizing t with
  | base =>
    have hu := fun x hx => hf i ⟨le_rfl,le_rfl⟩ x (Icc_subset_Icc hi.1 hj.2 hx) hx
    rw [jumps,Finset.Ico_self,Finset.sum_empty,add_zero]
    exact arc_closed_left hs (fun x hx => (hu x hx).1) hd (fun x hx => (hu x (Ico_subset_Icc_self hx)).2 hx.2)
  | succ j h ih =>
    have hr := hi.2.trans (hm (Nat.succ_le_succ h))
    have hu := ih (right_mem_Icc.mpr (hm (Nat.le_succ j))) hr
      (fun l hl x hx hx' => by
        obtain ⟨hd,hv⟩ := hf l ⟨hl.1,hl.2.trans (Nat.le_succ _)⟩ x hx
          (Icc_subset_Icc le_rfl hj.1 hx')
        exact ⟨hd,fun hxt => hv (hxt.trans_le hj.1)⟩)
    have hv (x) (hx : x ∈ Icc (tick (j+1)) t) := hf (j+1) ⟨h.trans (Nat.le_succ _),le_rfl⟩ x
      (Icc_subset_Icc le_rfl hj.2 hx) (Icc_subset_Icc hr le_rfl hx)
    have hw := arc_closed_left hj.1 (fun x hx => (hv x hx).1) hd (fun x hx => (hv x (Ico_subset_Icc_self hx)).2 hx.2)
    have hz := norm_sub_le_norm_sub_add_norm_sub (Y (j+1) t) (Y (j+1) (tick (j+1))) (Y i r)
    have ha := norm_sub_le_norm_sub_add_norm_sub
      (Y (j+1) (tick (j+1))) (Y j (tick (j+1))) (Y i r)
    unfold jumps at hu ⊢
    rw [Finset.sum_Ico_succ_top h]
    linarith only [hz,ha,hu,hw]


open PAM4D FixedMass
open TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth
open Shield.Alarm.Mass (radiusTime radius_deriv)
local notation "I" => Grid 4
variable {U V : ℕ → ℝ → I → ℝ} {a b d : ℝ}

/-- Weight the derivative at the evaluation radius. Its time integral
costs at most the final squared radius even on a long interval. -/
theorem mesh_fourth (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : t ∈ Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a + ((Finset.Ico i j).card:ℝ)*b ≤ d)
    (hf : ∀ l ∈ Icc i j, ∀ x ∈ Icc (tick l) (tick (l+1)), x ∈ Icc r t →
      (∀ k, HasDerivAt (fun y => U l y k) (V l x k) x) ∧ (x < t →
        Thermal.Estimate (radiusTime x) (V l x) (radiusTime x*a)))
    (hc : ∀ l ∈ Ico i j, let x := tick (l+1)
      Thermal.Estimate (radiusTime x) (U (l+1) x - U l x) (radiusTime x*b)) :
    Thermal.Estimate (radiusTime t) (U j t - U i r) (radiusTime t*d) := by
  have ht := Shield.Alarm.Mass.pos t
  refine ⟨mul_nonneg ht.le ((add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hb)).trans hd),?_⟩
  intro k
  let c := Thermal.damp (radiusTime t) k
  let P := (1+frequency k)^2
  have hp : 0 ≤ P := sq_nonneg _
  have he : 0 < c := Thermal.pos _ _
  let Y l y := c*remainder (U l y) k
  let F l y := c*remainder (V l y) k
  have hh {x : ℝ} {f : I → ℝ} {u : ℝ} (hx : x ≤ t)
      (hf : Thermal.Estimate (radiusTime x) f (radiusTime x*u)) :
      ‖c*remainder f k‖ ≤ radiusTime x*u*P := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos he]
    exact (hf.later (time_order hx)).test k
  have h₀ : ‖Y j t - Y i r‖ ≤
      radiusTime t*(a*P) - radiusTime r*(a*P) + jumps tick Y i j := by
    refine mesh_closed_left (F:=F) (G:=fun x => 2*radiusTime x*(a*P))
      (D:=fun x => radiusTime x*(a*P)) hm hi hj hs hn
      (fun x => (radius_deriv x).mul_const _) ?_
    intro l hl x hx hr
    obtain ⟨h₁,h₂⟩ := hf l hl x hx hr
    refine ⟨(remainder_deriv h₁ k).const_mul c,fun hxt => (hh hr.2 (h₂ hxt)).trans ?_⟩
    change radiusTime x*a*P ≤ 2*radiusTime x*(a*P)
    exact (le_mul_of_one_le_left (mul_nonneg (mul_nonneg (Shield.Alarm.Mass.pos x).le ha) hp)
      (by norm_num : (1:ℝ) ≤ 2)).trans_eq (by ring)
  have h₁ : jumps tick Y i j ≤ ((Finset.Ico i j).card:ℝ) * (radiusTime t*b*P) := by
    refine le_trans (b:=∑ _l ∈ Finset.Ico i j, radiusTime t*b*P) (Finset.sum_le_sum ?_) ?_
    · intro l hl
      have hl' : l ∈ Ico i j := Finset.mem_Ico.mp hl
      have hx := (hm (show l+1 ≤ j from hl'.2)).trans hj.1
      unfold Y
      rw [← mul_sub,← remainder_sub]
      exact (hh hx (hc l hl')).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (time_order hx) hb) hp)
    rw [Finset.sum_const,nsmul_eq_mul]
  change c * |remainder _ k| ≤ _*P
  rw [← abs_of_pos he,← abs_mul,← Real.norm_eq_abs,remainder_sub,mul_sub]
  exact h₀.trans ((add_le_add (sub_le_self _
    (mul_nonneg (Shield.Alarm.Mass.pos r).le (mul_nonneg ha hp))) h₁).trans
    ((le_of_eq (by ring : radiusTime t*(a*P)+((Finset.Ico i j).card:ℝ)*(radiusTime t*b*P) =
      radiusTime t*(a+((Finset.Ico i j).card:ℝ)*b)*P)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd ht.le) hp)))

end Critical.Tangent.Cubic

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTaylorFlowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open TwoLoop.Return.Difference
include hw in
theorem warm_pressure {s₀ : ℝ} {X : Bloc} (hm : MovingProbes m)
    (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) (hn : Wide N) (hs : 0 ≤ σ)
    (he : Evidence law₀ (h.records s₀ X j y) (radiusTime y) N σ) :
    Fourth.Thermal.Estimate (radiusTime y)
      (Cubic.force law₀ (Readout.reference h.data) y (h.records s₀ X j y))
      (radiusTime y*σ) := by
  obtain ⟨U,hU,hUV,_,hB,hD,_⟩ := he
  have hS := h.observation_time hj hy
  rw [show (h.contact hj hy).S = radiusTime y by
    change Real.exp (- -y)^2 = Real.exp y^2;rw [neg_neg]] at hS
  have hd := residual_stencil hU (matrixCube_of_upper h.data.symm h.data.cube) hUV hD
  have hv := h.records_balanced hm s₀ X hj hy
  have hp := h.finite_jet hw hj (forward s₀ x.2.1 X)
  have hz := duo_force hU hUV hB hd
    ((h.active hj hy).sources (h.safe_meas hj) hp hv)
    (fun k => Cubic.warm_small (Alarm.Mass.pos _).le k)
  have hr := restore_thermal hz (Alarm.Mass.pos y) hS
  have h₁ := hn.high_price hs
  have hn' : 1 ≤ Tangent.Origin.root N := by linarith only [hn.2.1]
  have hh := h₁.trans (div_le_div_of_nonneg_left hs
    (by norm_num : (0:ℝ) < 4000000000) (by
      have h₂ : Tangent.Origin.root N ≤ Tangent.Origin.root N^25 :=
        by simpa only [pow_one] using (pow_le_pow_right₀ hn' (by decide : 1 ≤ (25:ℕ)))
      exact hn.2.1.trans h₂))
  refine hr.fourth.weaken (mul_le_mul_of_nonneg_left ?_ (Alarm.Mass.pos y).le)
  linarith only [hh,hs]

end Room
end Gauge
end Critical.Shield.Method.Vary

