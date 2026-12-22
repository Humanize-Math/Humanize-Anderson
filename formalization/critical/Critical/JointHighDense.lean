import Critical.JointHighBare

/-! Extend convergence on compact products to the complete L²
space. One multiplier is kept smooth during each density argument. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Direct
open scoped ComplexConjugate

variable {ω : ℕ → Space Ω} {z : Space Ω} {R : Point.High.Inverse} {d : ℕ}
    {h : EuclideanRealL2}

theorem initial_swap (u y : EuclideanRealL2) : initial b z u y = initial b z y u := by
  let k := (b.window z).view.adjoint
  let d := b.a.pre 0
  have he := d.symm z (k u) (k y)
  simp only [initial,inner_neg_right,Complex.neg_re]
  congr 2
  rw [← he,← Complex.conj_re ⟪k y,d.V z (k u)⟫_ℂ,inner_conj_symm]

theorem initial_sub (u y w : EuclideanRealL2) :
    initial b z u (y-w) = initial b z u y-initial b z u w := by
  simp only [initial,map_sub,neg_sub,inner_sub_right,inner_neg_right,Complex.neg_re,Complex.sub_re]
  ring

theorem initial_bound (u y : EuclideanRealL2) {C : ℝ} (hc : radiusTime b.x * ‖(b.a.pre 0).V z‖ ≤ C) :
    |initial b z u y| ≤ C*‖u‖*‖y‖ := by
  let w := b.window z
  let T := (b.a.pre 0).V z
  have ht : 0 < radiusTime b.x := w.pos
  rw [initial,abs_mul,abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)) ht.le).trans ?_
  rw [norm_neg]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (w.lift_norm u) ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (w.lift_norm y) (norm_nonneg _))) (norm_nonneg _)
      (norm_nonneg _)) ht.le).trans ?_
  rw [mul_left_comm ‖u‖,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _)

theorem initial_extend (a : Direct.List) {C : ℝ}
    (hc : ∀ᶠ n in atTop, radiusTime (v n).x * ‖((v n).a.pre 0).V (ω n)‖ ≤ C)
    (k : RareWeakPDETest) (h : EuclideanRealL2)
    (hh : ∀ i, Tendsto (fun n => initial (v n) (ω n) k.asLp (a.probe i).asLp) atTop
      (𝓝 (Direct.charge h k (a.probe i).asLp))) (y : EuclideanRealL2) :
    Tendsto (fun n => initial (v n) (ω n) k.asLp y) atTop (𝓝 (Direct.charge h k y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (charge_continuous h k).continuousAt (ε/3) hp
  have hC : 0 ≤ C := by
    obtain ⟨n,hn⟩ := hc.exists
    exact (mul_nonneg (Mass.pos _).le (norm_nonneg _)).trans hn
  obtain ⟨i,hi⟩ := a.dense.exists_dist_lt y
    (lt_min hδ (div_pos hp (by positivity : 0 < C*‖k.asLp‖+1)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hi
  rw [dist_comm] at h₁
  have ha := hd h₁
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at h₂
  filter_upwards [hc,Metric.tendsto_nhds.mp (hh i) _ hp] with n hn hm
  let q := (a.probe i).asLp
  let F := initial (v n) (ω n) k.asLp
  have hd : dist (F y) (F q) < ε/3 := by
    rw [Real.dist_eq]
    unfold F
    rw [← initial_sub]
    refine (initial_bound _ _ hn).trans_lt ?_
    change ‖y-q‖*(C*‖k.asLp‖+1) < ε/3 at h₂
    linarith only [h₂,norm_nonneg (y-q)]
  exact (dist_triangle (F y) (F q) (Direct.charge h k y)).trans_lt
    ((add_lt_add hd ((dist_triangle _ (Direct.charge h k q) _).trans_lt (add_lt_add hm ha))).trans_eq
      (by ring))


theorem initial_limit (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) (a : Direct.List)
    (hu : ∀ᶠ n in atTop, ω n ∉ changed φ (Seed.copy W 0) B (v n).a.i)
    (ht : ∀ i, Tendsto (fun n => compactFamily W φ v a n (ω n) i) atTop
      (𝓝 ⟪a.test i,h⟫_ℝ)) (k : RareWeakPDETest) (y : EuclideanRealL2) :
    Tendsto (fun n => (v n).initial (ω n) k.asLp y) atTop (𝓝 (Direct.charge h k y)) := by
  have hc : ∀ᶠ n in atTop, radiusTime (v n).x * ‖((v n).a.pre 0).V (ω n)‖ ≤ Direct.price q d :=
    .of_forall fun n =>
    (hv n).price (hj n) (ω n) 0 (Nat.zero_le _)
  refine initial_extend a hc k h (fun i => ?_) y
  let l := a.probe i
  have he := initial_extend a hc l h (fun j => initial_entries hv hN hj a hu ht i j) k.asLp
  have hs : Direct.prod k l = Direct.prod l k := by
    unfold Direct.prod
    congr 1
    exact mul_comm _ _
  rw [charge_prod,hs,← charge_prod]
  exact he.congr' (.of_forall fun _ => initial_swap _ _)

end PointCut.Look
end Critical.Shield.Method
