import Critical.SpatialRegain

/-! The terms in a single heat difference are charged to the local
screened kernel, the active masks in the adjacent levels, and a
uniform small remainder from more distant levels. -/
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

def Discount (o : Optic (Space Ω) β) (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (s d : ℝ) (z : Space Ω) (x : UnitTorus) :=
  Quiet a W (ticks a) j s o.κ d z x ∧
  ∀ y : Contact (Space Ω) β, Frozen a (lastAt a.r j (s^2)) s y →
    LocalSlot y z s (o.κ/6) o.γ (o.D*d) x

theorem discount_one (h : Channel a W₀ j w M hG) (o : Optic (Space Ω) β)
    (hs : Small s) (z : Space Ω) (x : UnitTorus) :
    Discount o a W₀ j s 1 z x := by
  refine ⟨quiet_one _ _ _ _ _ _ hs.pos o.hk.le,fun y hy => ?_⟩
  rw [mul_one]
  exact o.large hs hG y z (hy.symbol.trans h.symbol) hy.time (hy.ready z) x

theorem residual_charge (h : Channel a W₀ j w M hG) (hs : Small s)
    (ht : a.τ ≤ s^2) (hd : 0 < d) (hd' : d ≤ 1) (hq : Discount o a W₀ j s d z x)
    (top : Top (a.pre j) z u w ξ A) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hh : ∀ y, W y s o.κ u ≤ s^2*T) :
    W x s o.κ ((a.pre (lastAt a.r j (s^2))).A z ⟨u,top.dom⟩) ≤
      o.E*s^2*(A/w^2) + (leak q (ticks a)*T + localFee q*d*(W x s o.η u/s^2)) := by
  let f : UnitTorusDomain := ⟨u,top.dom⟩
  let R (l : ℕ) := (a.pre l).A z f
  let i := lastAt a.r j (s^2)
  let k := lastAt a.r j (s^2*(ticks a)^2)
  have he : o.η ≤ o.κ := by linarith only [o.half,o.hk]
  have h₁ := remote h.base h.plan h.bound hs.pos hT f hh (x := x) (z := z)
  have h₂ := adjacent h.base h.plan h.bound hs.pos hs.unit ht o.hk.le o.half
    (o.masks hs o.hk le_rfl) (o.masks hs o.he he) hd hd' hq.1 f
  have h₃ : W x s o.κ (R j) ≤ o.E*s^2*(A/w^2) := by
    refine o.windowK hs (b := 0) (by linarith only [o.hk]) (by positivity) x _ ?_
    filter_upwards [top.rhs] with y hy
    simpa only [window,neg_zero,zero_mul,Real.exp_zero,one_mul] using hy
  have h₄ := (W_triangle x s o.κ (R j) (R k) (R i)).trans (add_le_add h₁ h₂)
  refine le_trans ?_ (add_le_add h₃ h₄)
  change W x s o.κ (R i) ≤ _
  rw [W,W,W,map_sub]
  simpa only [sub_sub_cancel] using norm_sub_le (Decay.weight (radial x s o.κ) (R j))
    (Decay.weight (radial x s o.κ) (R j) - Decay.weight (radial x s o.κ) (R i))

def cellFee (o : Optic Z β) (q : Plan β) :=
  48*o.C^2*o.B*o.D + 6*o.C/β*localFee q

theorem cellFee_nn (o : Optic Z β) (q : Plan β) : 0 ≤ cellFee o q := by
  have := o.hB
  have := o.hc
  have := q.beta
  have := localFee_nn q
  have := o.hd
  unfold cellFee
  positivity

theorem raw_step (h : Channel a W₀ j w M hG) (hs : Small s)
    (ht : a.τ ≤ s^2) (hu : s^2 ≤ w^2) (hf : 0 < t) (he : s^2 = 3*t)
    (hd : 0 < d) (hd' : d ≤ 1) (hq : Discount o a W₀ j s d z x)
    (top : Top (a.pre j) z u w ξ A) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hh : ∀ y, W y s o.κ u ≤ s^2*T) :
    ‖value hG hf u x - value hG (by positivity : 0 < 4*t) u x‖ ≤
      cellFee o q*d*(W x s o.η u/s^2) + 6*o.C/β*leak q (ticks a)*T +
        6*o.C/β*o.E*A*(s^2/w^2) := by
  obtain ⟨y,hy⟩ := h.retain hs.pos ht hu le_rfl
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h.plan.one))
  have hg := (o.green hs hG y z (hy.symbol.trans h.symbol) hy.time (hy.ready z)).1
  have hk : 0 ≤ o.D*d := mul_nonneg (zero_le_one.trans o.hd) hd.le
  have hh' : o.η ≤ max o.κ o.ξ :=
    le_trans (by linarith only [o.half,o.hk] : o.η ≤ o.κ) (le_max_left _ _)
  have hβ := q.beta
  have hc := o.hc
  refine (increment_bound hG y z (hy.symbol.trans h.symbol) hf (hy.time.trans he)
    hs.pos hy.time (o.smooth hs o.hk (le_max_left _ _)) (o.smooth hs o.he hh') hg
    ⟨u,top.dom⟩ x hk o.hB (o.charge hs hk y z x (hq.2 y hy))).trans ?_
  rw [hy.phase]
  have hx := residual_charge h hs ht hd hd' hq top hA hT hh
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ 6*o.C/β))).trans_eq ?_
  unfold cellFee
  simp only
  ring

end Critical.Shield.Spatial
