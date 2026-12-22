import Critical.SpatialGain

/-! Reconstruction at a retained coarse time. Here the only error
relative to the full equation consists of changes beyond the
square of the integer cutoff parameter. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

abbrev ticks (a : Course (Space Ω) m) : ℝ := ⌊a.i.length⌋₊

def leak (q : Plan β) (n : ℝ) := feeFactor q*q.setup.M/n^2

theorem leak_nn (q : Plan β) (n : ℝ) : 0 ≤ leak q n :=
  div_nonneg (mul_nonneg (feeFactor_pos q).le q.setup.nonneg) (sq_nonneg _)

structure Channel (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (w M : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)) : Prop where
  plan : Schedule W a (ticks a) M
  hd : β ≤ 10*q.setup.δ
  bound : j ≤ a.r.k
  symbol : a.a = matrixHeat G hG
  bottom : a.τ ≤ w^2
  last : w^2 ≤ (1+10*q.setup.δ/2)*a.r.t j
  small : Small (2*w)
  pos : 0 < w
  base : ∀ i, (a.pre i).ref.D = a.a.D
  ready : ∀ z, a.r.t j/(ticks a)^2 ≤ w^2 → Prepared ((a.pre j).V z) w Method.heatCost
  freeze : ∀ {r s : ℝ}, 0 < r → a.τ ≤ r^2 → r^2 ≤ w^2 → r^2 ≤ s → s ≤ r^2*(ticks a)^2 →
    ∃ y : Contact (Space Ω) β, Frozen a (lastAt a.r j s) r y

theorem Channel.retain (h : Channel a W₀ j w M hG) (hr : 0 < r)
    (h₀ : a.τ ≤ r^2) (h₁ : r^2 ≤ w^2) (h₂ : r^2 ≤ s)
    (h₃ : s ≤ r^2*(ticks a)^2) :
    ∃ y : Contact (Space Ω) β, Frozen a (lastAt a.r j s) r y := by
  exact h.freeze hr h₀ h₁ h₂ h₃

def recCost (o : Optic Z β) := 6*o.C/β*o.F + 2/β*o.F

theorem rec_nn (o : Optic Z β) (hβ : 0 < β) : 0 ≤ recCost o := by
  have := o.hc
  have := o.hF
  unfold recCost
  positivity

theorem recover (h : Channel a W₀ j w M hG)
    (hr : Small r) (h₀ : a.τ ≤ r^2) (h₁ : r^2 ≤ w^2)
    (top : Top (a.pre j) z u w ξ A) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hu : ∀ x, W x r o.ξ u ≤ r^2*T)
    (x : UnitTorus) (hv : 0 ≤ v) (hv' : r^2*(A/w^2) ≤ v)
    (hb : b*r ≤ o.ξ/3)
    (he : ∀ᵐ y ∂ν, window b x y * ‖heat a.a (r^2/2) u y‖ ≤ v) :
    W x r o.ξ u ≤ r^2*(recCost o*v + 2/β*leak q (ticks a)*T) := by
  obtain ⟨y,hy⟩ := h.retain hr.pos h₀ h₁
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (n := 2) h.plan.one)) le_rfl
  have hg := (o.green hr hG y z (hy.symbol.trans h.symbol) hy.time (hy.ready z)).2
  let f : UnitTorusDomain := ⟨u,top.dom⟩
  have hheat : W x r o.ξ (heat y.a (y.S/2) f) ≤ o.F*r^2*v := by
    rw [hy.symbol,hy.time]
    exact o.windowI hr hb hv x _ he
  have ha : W x r o.ξ ((a.pre j).A z f) ≤ o.F*v := by
    have hi := o.hi
    refine (o.windowI hr (b := 0) (by linarith)
      (by positivity : 0 ≤ A/w^2) x _ ?_).trans ?_
    · filter_upwards [top.rhs] with y hh
      simpa only [window,neg_zero,zero_mul,Real.exp_zero,one_mul] using hh
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hv' o.hF
  have hy' : W x r o.ξ (y.b.A z f) ≤ o.F*v + leak q (ticks a)*T := by
    rw [hy.phase]
    have he := remote h.base h.plan h.bound hr.pos hT f hu (x := x) (z := z)
    refine le_trans ?_ (add_le_add ha he)
    rw [W,W,W,map_sub]
    simpa only [sub_sub_cancel] using norm_sub_le
      (Decay.weight (radial x r o.ξ) ((a.pre j).A z f))
      (Decay.weight (radial x r o.ξ) ((a.pre j).A z f) -
        Decay.weight (radial x r o.ξ) ((a.pre (lastAt a.r j (r^2*(ticks a)^2))).A z f))
  have hC := o.hc
  have hβ := q.beta
  refine (solve_bound hG y z (hy.symbol.trans h.symbol) hr.pos hy.time
    (o.smooth hr o.hi (le_max_right _ _)) hg f x).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hheat (by positivity))
    (mul_le_mul_of_nonneg_left hy' (by positivity))).trans_eq ?_
  unfold recCost
  ring

end Critical.Shield.Spatial
