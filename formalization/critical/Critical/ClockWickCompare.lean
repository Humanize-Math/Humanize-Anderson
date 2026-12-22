import Critical.ClockWickBalance

/-! Backward comparison for the difference between the mass and its leading value. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 220000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)

variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}

open Return.Difference

variable {t : ℝ}


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]



namespace Pin



open Shield.Method.WickPrefix

private theorem bulk_equation {c : ℝ} (hc : 1000000 ≤ c) (he : N = c^16)
    (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det) (h : Valid r j)
    (hp : ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)), 0 < r.profile j t)
    (h₂ : ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
      |bulkRate r G j t| ≤ 2*threshold N (r.logRadius 0) t)
    (hl : r.logRadius j ≤ a) (hh : d ≤ r.logRadius (j+1)) :
    Backward.Equation (fun t => 1000000000000*bulk r G j t) 2 c 1 (r.logRadius 0) u a d := by
  have hs := Icc_subset_Icc hl hh
  refine ⟨?_,?_⟩
  · have hz : Continuous ground := by unfold ground radiusTime; fun_prop
    unfold bulk amplitude
    exact continuousOn_const.mul ((hz.continuousOn.mul ((h.cont 0).1.mono hs)).add
      (continuousOn_const.mul ((h.scalar_cont G).mono hs)))
  intro t ht
  have ht' := Ioo_subset_Ioo hl hh ht
  have hd := bulk_deriv h ht' ha (div_pos (hp t (Ioo_subset_Icc_self ht')) hg)
  refine ⟨(2:ℝ),1000000000000*bulkRate r G j t,?_,by norm_num,?_⟩
  · have hm := hd.const_mul (1000000000000:ℝ)
    rw [mul_add,mul_left_comm (1000000000000:ℝ) (2:ℝ)] at hm
    exact hm
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1000000000000)]
  have hh := h₂ t ht'
  unfold WickPrefix.threshold at hh
  rw [(floor_bounds hc he).1] at hh
  simp only [Backward.envelope,neg_one_mul,one_mul]
  linarith only [hh,abs_nonneg (bulkRate r G j t),Real.exp_pos (-(u-t))]

private theorem scaled_jump {x y : ℝ} (h : |y-x| ≤ 2*(1/N^4)) :
    |1000000000000*x-1000000000000*y| ≤ 2000000000000/N^4 := by
  rw [abs_sub_comm,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1000000000000)]
  rw [div_eq_mul_inv] at h ⊢
  linarith only [h]

private theorem scaled_terminal {c x : ℝ} (hc : 0 < c) (h : |x| ≤ 1/1000000000000) :
    |1000000000000*x| ≤ 2/2 * Backward.envelope c 1 l u u := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1000000000000)]
  simp only [Backward.envelope,sub_self,mul_zero,Real.exp_zero,one_mul]
  linarith only [h,Real.exp_pos (-(1:ℝ)*(u-l)),(by positivity : 0 < 1/c^23)]

theorem bulk_compare {c : ℝ} (hn : 0 < N) (hc : 1000000 ≤ c) (he : N = c^16)
    (hu : u ≤ r.logRadius (r.k+1)) (hcount : r.k * (2000000000000/N^4) ≤ 1/c^23)
    (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det)
    (hv : ∀ j ≤ r.k, Valid r j)
    (hp : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)), 0 < r.profile j t)
    (h₁ : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
      |bulk r G j t| ≤ 1/1000000000000)
    (h₂ : ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
      |bulkRate r G j t| ≤ 2*threshold N (r.logRadius 0) t)
    (hj₀ : Segments.Changes (r:=r) (G:=G) (N:=N))
    (hj₁ : ∀ j < r.k, let x := r.logRadius (j+1)
      |amplitude r (j+1) x-amplitude r j x| ≤ 1/N^4) :
    ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)), t ≤ u →
      1000000000000*|bulk r G j t| ≤
        2*(tiny N^736 + Real.exp (-(t-r.logRadius 0)) + Real.exp (-(u-t))) := by
  let F (j : ℕ) (t : ℝ) := 1000000000000*bulk r G j t
  have hc' : 0 < c := by linarith only [hc]
  have hw : Backward.Window F r.logRadius r.k 2 c 1 (r.logRadius 0) u (r.logRadius 0)
      (2000000000000/N^4) := by
    refine ⟨hc',le_rfl,zero_lt_one,le_rfl,hu,r.ordered,?_,by positivity,hcount,?_,?_⟩
    · intro j hj a d hl hh _ _ _
      exact bulk_equation hc he ha hg (hv j hj) (hp j hj) (h₂ j hj) hl hh
    · intro j hj
      let x := r.logRadius (j+1)
      have h₀ : |B r (j+1) G x - B r j G x| ≤ 1/N^4 := (hj₀ j hj).1
      have h₁ : |amplitude r (j+1) x-amplitude r j x| ≤ 1/N^4 := hj₁ j hj
      have hx : |bulk r G (j+1) x-bulk r G j x| ≤ 2*(1/N^4) := by
        rw [bulk,bulk,add_sub_add_comm,← mul_sub]
        apply (abs_add_le ..).trans
        rw [abs_mul,abs_of_pos κ_pos,two_mul]
        exact add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) κ_le).trans h₀)
      exact scaled_jump hx
    · intro j hj ht
      exact scaled_terminal hc' (h₁ j hj u ht)
  have hbefore (j : ℕ) (hj : j ≤ r.k) : r.logRadius 0 ≤ r.logRadius j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      exact (ih hj').trans (r.ordered _ hj')
  intro j hj t ht htu
  have h := hw.bound j hj t ht ⟨(hbefore j hj).trans ht.1,htu⟩
  unfold F at h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1000000000000)] at h
  rw [(floor_bounds hc he).1]
  simp only [Backward.envelope,neg_one_mul,one_mul] at h
  exact h

end Pin
end Character
end Critical.TwoLoop.Physical
