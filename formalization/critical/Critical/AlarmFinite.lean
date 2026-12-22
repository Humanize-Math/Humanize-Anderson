import Critical.LocalRefreshExterior

/-! Exact propagation radius and comparison on arbitrary L² vectors.
For each insertion we use one support enlargement on either side of
the mask. The bound is the largest radius, not the sum of the radii. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Method
open scoped ComplexConjugate

private abbrev μ : Measure UnitTorus := volume


private theorem reflected {K : UnitTorus × UnitTorus → ℂ}
    (hk : Measurable K) {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B)
    {J : UnitTorus × UnitTorus → ℂ} (hj : Measurable J)
    (hJ : ∀ z, ‖J z‖ ≤ B) (he : ∀ z, J z = conj (K z.swap)) :
    (boundedIntegralKernelOperator (μ := μ) hk hb hK).adjoint =
      boundedIntegralKernelOperator hj hb hJ := by
  ext f : 1
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,
    boundedIntegralKernelOperator_inner,boundedIntegralKernelOperator_inner,← integral_conj,
    ← integral_prod_swap]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simp only [he,map_mul,starRingEnd_self_apply,Prod.fst_swap,Prod.snd_swap]
  ring


private def reverseSpread {Φ : UnitTorusOperator} {S E : Set UnitTorus}
    (h : Screen.Spread Φ Eᶜ Sᶜ) : Screen.Spread Φ.adjoint S E where
  N z := conj (h.N z.swap)
  B := h.B
  measurable := Complex.continuous_conj.measurable.comp (h.measurable.comp measurable_swap)
  nonneg := h.nonneg
  bounded z := (Complex.norm_conj _).le.trans (h.bounded _)
  operator := by
    exact (congrArg (fun A : UnitTorusOperator => A.adjoint) h.operator).trans
      (reflected _ _ _ _ _ (fun _ => rfl))
  small := by simpa only [compl_compl] using h.large.compl
  large := by simpa only [compl_compl] using h.small.compl
  support x hx y hy := by
    change conj (h.N (y,x)) = 0
    rw [h.support y (by simpa using hy) x hx,map_zero]

def Inside (f : UnitTorusL2) (x : UnitTorus) (R : ℝ) : Prop :=
  ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ testing R x → f z = 0

namespace Inside
variable {f g : UnitTorusL2} {x : UnitTorus} {R D : ℝ}

theorem mono (hf : Inside f x R) (h : R ≤ D) : Inside f x D :=
  Filter.Eventually.mono hf fun _ hz h' => hz (fun he => h' (Metric.closedBall_subset_closedBall h he))

theorem add (hf : Inside f x R) (hg : Inside g x R) : Inside (f+g) x R := by
  filter_upwards [hf,hg,Lp.coeFn_add f g] with z hz h he h'
  rw [he,Pi.add_apply,hz h',h h',zero_add]

theorem smul (hf : Inside f x R) (b : ℂ) : Inside (b • f) x R := by
  filter_upwards [hf,Lp.coeFn_smul b f] with z hz he h'
  rw [he,Pi.smul_apply,hz h',smul_zero]

end Inside
variable (i : Cutoff) {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {x : UnitTorus} {R : ℝ} {u v : Tape j} {f : UnitTorusL2}

private theorem insertion (k : ℕ) (u : Tape j) (hf : Inside f x R) :
    Inside ((m.staged i r B c d a hn j k).U (fun _ => true) u f)
      x (R+Real.sqrt (r.t (k+1))) := by
  let l := m.staged i r B c d a hn j k
  let p := m.panel i r B c d a hn j k
  let w := Real.sqrt (r.t (k+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have ht : Screen.Truncated (l.full u) n :=
    ⟨rfl,_,l.measurable,l.range,χ_inner (r.pos _),χ_outer (r.pos _),rfl⟩
  have hs : MeasurableSet (testing R x) := measurableSet_closedBall
  have he : MeasurableSet (testing (R+w/2) x) := measurableSet_closedBall
  have hh : MeasurableSet (testing (R+w) x) := measurableSet_closedBall
  have hg : Inside (l.Φ f) x (R+w/2) := (ht.spread hs he (by
    intro z hz y hy
    have hz' : R+w/2 < dist z x := lt_of_not_ge hz
    have hy' : dist y x ≤ R := hy
    change w/10 ≤ dist z y
    linarith only [dist_triangle z y x,hz',hy',hw])).vanish f hf
  let b := p.K (fun _ => true) u (l.Φ f)
  have hb : Inside b x (R+w/2) := by
    filter_upwards [hg,p.apply_ae (fun _ => true) u (l.Φ f)] with z hz hu h'
    simp [b,hu,hz h']
  have hv : Inside (l.Φ.adjoint b) x (R+w) := (reverseSpread
    (ht.spread hh.compl he.compl (by
      intro z hz y hy
      have hz' : dist z x ≤ R+w/2 := not_not.mp hz
      have hy' : R+w < dist y x := lt_of_not_ge hy
      change w/10 ≤ dist z y
      linarith only [dist_triangle y z x,dist_comm z y,hz',hy',hw]))).vanish b hb
  exact hv.smul ((l.M/l.t:ℝ):ℂ)

theorem propagate {w : ℝ} (hw : 0 ≤ w) (hj : j < r.k)
    (ht : Real.sqrt (r.t j) ≤ w) (u : Tape j) (hf : Inside f x R) :
    Inside ((m.startAt i r B c d a hn j j).V u f) x (R+w) := by
  suffices H : ∀ l ≤ j, Inside ((m.startAt i r B c d a hn j l).V u f) x (R+w) from
    H j le_rfl
  intro l hl
  induction l with
  | zero =>
    let V := clampedPotential B i.strength i.ε (u 0) -
      ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
    change Inside (-torusMultiplication V f) x (R+w)
    apply Inside.mono (R := R) _ (le_add_of_nonneg_right hw)
    filter_upwards [hf,torusMultiplication_coe V f,Lp.coeFn_neg (torusMultiplication V f)]
      with z hz hv he h'
    rw [he,Pi.neg_apply,hv,hz h',mul_zero,neg_zero]
  | succ l ih =>
    have hh := (Real.sqrt_le_sqrt (r.increasing hl (Nat.le_of_lt hj))).trans ht
    exact (ih (Nat.le_of_succ_le hl)).add ((insertion i m r B c d a hn j l u hf).mono
      (add_le_add_left hh _))

end Critical.Shield.Alarm
