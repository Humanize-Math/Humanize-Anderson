import Critical.ClockModePair

/-! The covariance source, seed and insertion bounds imply Wdirect along the retained path. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}






open Quadrature

namespace Stable

variable {F V : ℕ → ℝ → ℝ} {M η c ε : ℝ}

/-- Values at birth, finite insertion differences, and the smooth arc source. -/
structure Control (r : v.Retained) (F V : ℕ → ℝ → ℝ) (M η ω l u ε : ℝ) : Prop where
  start : |F 0 (r.logRadius 0)| ≤ M/2*weight η ω l u (r.logRadius 0)
  switch : ∀ j < r.k, r.logRadius (j+1) ≤ u →
    |F j (r.logRadius (j+1))-F (j+1) (r.logRadius (j+1))| ≤ ε
  flow : ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < u →
    |V j t| ≤ M/8*weight η ω l u t

structure Through (r : v.Retained) (G : KineticMatrix) (M η ω ε : ℝ) : Prop where
  cube : matrixCube G (1/8)
  positive : 0 ≤ η
  constant : 0 ≤ M
  rate : 0 < ω
  slow : ω ≤ 1
  nonneg : 0 ≤ ε
  amount : r.k*ε ≤ M/2*η
  regular : ∀ j ≤ r.k, Valid r j
  variance : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)), 0 < r.profile j t

namespace Through
variable (h : Through r G M η ω ε)
include h

theorem solve (k : Grid 4) (hf : Control r F V M η ω l u ε)
    (hc : ∀ j ≤ r.k, ContinuousOn (F j) (Icc (r.logRadius j) (r.logRadius (j+1))))
    (hd : ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
      HasDerivAt (F j) (-(multiplier G k t)*F j t+V j t) t) :
    Run F r.logRadius r.k M η ω l u ε := by
  refine ⟨h.positive,h.constant,h.rate,h.slow,r.ordered,?_,h.nonneg,h.amount,hf.switch,hf.start⟩
  intro j hj d h₀ hu
  refine ⟨(hc j hj).mono (Icc_subset_Icc le_rfl h₀.2),?_⟩
  intro t ht
  have he : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)) := ⟨ht.1,ht.2.trans_le h₀.2⟩
  exact ⟨_,_,hd j hj t he,by unfold multiplier; linarith only [arg_nonneg h.cube (Mass.pos t) k],
    hf.flow j hj t he (ht.2.trans_le hu)⟩

variable [IsProbabilityMeasure μ]

theorem pair (k : Grid 4)
    (hf : Control r (pairValue r G k) (pairCost r G k) M η ω l u ε) :
    Run (pairValue r G k) r.logRadius r.k M η ω l u ε := by
  apply h.solve k hf
  · intro j hj
    exact (seminorm_cont ((h.regular j hj).defect_cont G 0 k (h.variance j hj)) G k).div_const _
  intro j hj t ht
  have hh := (h.regular j hj).source_deriv G 0 k ht (h.variance j hj t (Ioo_subset_Icc_self ht))
  convert (seminorm_deriv hh G k).div_const (1+axisValue G k) using 1
  unfold pairValue pairCost
  ring

theorem axis (m k : Grid 4)
    (hf : Control r (axisValueAt r G m k) (axisCost r G m k) M η ω l u ε) :
    Run (axisValueAt r G m k) r.logRadius r.k M η ω l u ε := by
  apply h.solve k hf
  · intro j hj
    have hc (p) := (h.regular j hj).defect_cont G p k (h.variance j hj)
    exact seminorm_cont ((((hc m).add (hc (-m))).div_const 2).sub (hc 0)) G k
  intro j hj t ht
  have hh (p) := (h.regular j hj).source_deriv G p k ht (h.variance j hj t (Ioo_subset_Icc_self ht))
  exact seminorm_deriv ((((hh m).add (hh (-m))).div_const 2).sub (hh 0)) G k

end Through

theorem unweight {x H : ℝ} {k : Grid 4}
    (h : |seminorm G k t x| ≤ H) :
    |x| ≤ radiusTime t*H*Real.exp (arg G (radiusTime t) k/4) := by
  have hp := Mass.pos t
  have he := Real.exp_pos (-(arg G (radiusTime t) k/4))
  rw [seminorm,damp,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_mul,abs_of_pos he] at h
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (arg G (radiusTime t) k/4)).le
  rwa [mul_comm _ |x|,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one,
    mul_comm H] at hh

def PairInput (r : v.Retained) (G : KineticMatrix) (C c ω l u ε : ℝ) : Prop :=
  ∀ k, Control r (pairValue r G k) (pairCost r G k) (C/1600) (1/c^23) ω l u ε ∧
    ∀ i m, Control r (axisValueAt r G (direction i m) k) (axisCost r G (direction i m) k)
      (C/1600) (1/c^23) ω l u ε

theorem PairInput.bounds [IsProbabilityMeasure μ]
    (h : Through r G (C/1600) (1/c^23) ω ε) (hf : PairInput r G C c ω l u ε)
    (hj : j ≤ r.k) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hu : t ≤ u)
    (h₁ : radiusTime t ≤ 1) (hc : 0 < c) (hC : 0 ≤ C) (hb : 0 < B r j G t)
    (hb' : 1/B r j G t ≤ c^18) (hc' : 1 ≤ c) :
    Backward.CovarianceBound r j G C c ω l u t := by
  intro k
  have hw := h.rate
  let W := Backward.envelope c ω l u t
  let a := arg G (radiusTime t) k
  have hp := Mass.pos t
  have ha : 0 ≤ a := arg_nonneg h.cube hp k
  have he : 0 ≤ W := by unfold W Backward.envelope; positivity
  have hv := Backward.covered (c:=c) (ω:=ω) (t:=t) (l:=l) (u:=u) hc' hb hb'
  have hb₀ : Real.exp (a/4) ≤ Real.exp (a/2) := Real.exp_le_exp.mpr (by linarith only [ha])
  have hb₁ : (radiusTime t+a)*Real.exp (a/4) ≤ 5*Real.exp (a/2) := by
    have he := Real.add_one_le_exp (a/4)
    rw [show a/2 = a/4+a/4 by ring,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [he,h₁,ha]) (Real.exp_pos _).le
  constructor
  · have hh := (h.pair k (hf k).1).bound j hj ht hu
    have hg : 0 < 1+axisValue G k := add_pos_of_pos_of_nonneg zero_lt_one (form_nonneg h.cube _)
    rw [pairValue,abs_div,abs_of_pos hg,div_le_iff₀ hg] at hh
    refine (unweight hh).trans ?_
    change radiusTime t*(C/1600*W*(1+axisValue G k))*Real.exp (a/4) ≤ C/320*W*Real.exp (a/2)
    have hx : radiusTime t*(1+axisValue G k) = radiusTime t+a := by
      unfold a arg axisValue
      ring
    rw [show radiusTime t*(C/1600*W*(1+axisValue G k))*Real.exp (a/4) =
      C/1600*W*((radiusTime t+a)*Real.exp (a/4)) by rw [← hx]; ring]
    linarith only [mul_le_mul_of_nonneg_left hb₁ (show 0 ≤ C*W by positivity)]
  intro i m
  have hh := (h.axis _ k ((hf k).2 i m)).bound j hj ht hu
  change |seminorm G k t _| ≤ _ at hh
  refine (unweight hh).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hb₀ (Real.exp_pos _).le ?_) hp.le
  · exact mul_le_mul (by linarith only [hC]) hv he (by positivity)
  · exact mul_nonneg (by positivity) (he.trans hv)

end Stable
end Critical.TwoLoop.Physical

