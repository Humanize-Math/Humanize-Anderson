import Critical.SpatialDynamic

/-! Any expensive dyadic observation has a concrete witness at
comparable scale. All constants are set before the exceptional
scale count is requested. -/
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

structure Threshold (o : Optic Z β) (q : Plan β) (ξ : ℝ) where
  d : ℝ
  R : ℝ
  L : ℝ
  K : ℝ
  positive : 0 < d
  unit : d ≤ 1
  large : 1 ≤ K
  small : priceFactor o q ξ*d ≤ Real.exp (speed β)-1
  far : Real.exp (-R)*(Real.exp (priceFactor o q ξ)-1) ≤ Real.exp (speed β)-1
  mask : Real.exp (-(o.κ/3)*L) ≤ d
  time : 1/d ≤ K
  inner : 6*R/o.ξ + L ≤ K
  radius : 6*R/o.ξ ≤ K

theorem threshold (o : Optic Z β) (q : Plan β) (ξ : ℝ) :
    Nonempty (Threshold o q ξ) := by
  let J := priceFactor o q ξ
  have hj : 0 ≤ J := price_nn o q ξ
  have hs : 0 < speed β := div_pos q.beta (by norm_num)
  let d := min 1 (speed β/(J+1))
  have hd : 0 < d := by unfold d; positivity
  have hu : d ≤ 1 := min_le_left _ _
  have hx : J*d ≤ Real.exp (speed β)-1 := by
    have hh := (le_div_iff₀' (by positivity : 0 < J+1)).mp
      (show d ≤ speed β/(J+1) from min_le_right _ _)
    linarith only [hh,hd,Real.add_one_le_exp (speed β)]
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (Real.exp J-1))
  rw [zero_mul] at he
  obtain ⟨R,hR⟩ := (he.eventually (gt_mem_nhds (by linarith only [hs,Real.add_one_le_exp (speed β)] : 0 < Real.exp (speed β)-1))).exists
  let L := -Real.log d/(o.κ/3)
  have hl : Real.exp (-(o.κ/3)*L) ≤ d := by
    have hk := o.hk
    rw [show -(o.κ/3)*L = Real.log d by unfold L; field_simp; ring, Real.exp_log hd]
  refine ⟨d,R,L,max (max 1 (1/d)) (max (6*R/o.ξ + L) (6*R/o.ξ)),hd,hu,
    (le_max_left _ _).trans (le_max_left _ _),hx,hR.le,hl,
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩

theorem witnessed (p : Threshold o q ξ) (ht : a.τ ≤ quarterTime t i)
    (hy : Active (slope o t) (payment o a W₀ j t p.d ξ z) (speed β) p.R x i) :
    exception a W₀ j t (o.κ/6) o.γ p.d p.K z x i := by
  obtain ⟨y,hr,hf⟩ := hy
  let s := stepRadius t i
  have hs : 0 < s := step_pos t i
  have hi := o.hi
  have hxy : dist x y ≤ 6*p.R/o.ξ*s := by
    change o.ξ/(6*s)*dist x y ≤ p.R at hr
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hr
    rw [div_mul_eq_mul_div,le_div_iff₀ hi]
    linarith only [hr]
  refine ⟨ht,?_⟩
  by_contra hn
  have hd : Discount o a W₀ j s p.d z y := by
    constructor
    · intro l hl h₀ h₁ u hm
      have hh : p.L ≤ dist y u/s := by
        by_contra! h
        have hdist : dist x u ≤ p.K*s := by
          refine (dist_triangle _ y _).trans ?_
          have hx := (div_lt_iff₀ hs).mp h
          exact (add_le_add hxy hx.le).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right p.inner hs.le)
        have htime : a.r.t (l+1) ≤ p.K*s^2 := h₁.trans (by
          rw [show s^2/p.d = 1/p.d*s^2 by ring]
          exact mul_le_mul_of_nonneg_right p.time (sq_nonneg _))
        exact hn (Or.inr ⟨l,hl,h₀,htime,u,hdist,hm⟩)
      have := o.hk
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (by linarith :
        -(o.κ/3) ≤ 0))).trans p.mask
    · intro v hv u u'
      have hl : LocalSlot v z s (o.κ/6) o.γ p.d y := by
        by_contra h
        exact hn (Or.inl ⟨v,y,hv,hxy.trans (mul_le_mul_of_nonneg_right p.radius hs.le),h⟩)
      exact (hl u u').trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_mul_of_one_le_left p.positive.le o.hd)
          (by positivity)) (Real.exp_pos _).le)
  unfold payment multiplier at hf
  rw [if_pos hd] at hf
  exact (not_lt_of_ge p.small) hf

end Critical.Shield.Spatial
