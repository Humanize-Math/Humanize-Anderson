import Critical.LocalMask
import Critical.LocalUpperForm

/-! A compressed comparison of the actual, temperature-dependent
additions. The multiplier needs to be close only in the enlargement by
the heat cutoff radius of this particular layer. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

private theorem weighted_integrable (p : C(UnitTorus,ℝ)) (v : UnitTorusL2) :
    Integrable (fun z => p z * ‖v z‖^2) (volume : Measure UnitTorus) := by
  have hv : Integrable (fun z : UnitTorus => ‖v z‖^2) :=
    (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
  refine (hv.const_mul ‖p‖).mono'
    (p.continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (p.norm_coe_le_norm z) (sq_nonneg _)

theorem correction_error {t n R η : ℝ} {e : Screen.Change t}
    (ht : 0 < t) (h : Screen.Truncated e n) (p q : C(UnitTorus,ℝ))
    {x : UnitTorus} (hn : 0 ≤ η)
    (he : ∀ z ∈ testing (R + Real.sqrt t) x, |p z - q z| ≤ η)
    (u : UnitTorusDomain) (hu : Screen.Supported u (testing R x)) :
    |(⟪(u:UnitTorusL2),Screen.correction e.M t e.Φ (Screen.multiplication p) u⟫_ℂ).re -
     (⟪(u:UnitTorusL2),Screen.correction e.M t e.Φ (Screen.multiplication q) u⟫_ℂ).re| ≤
      e.M/t*η*Screen.mass u := by
  have hS : MeasurableSet (testing R x) := measurableSet_closedBall
  have hT : MeasurableSet (testing (R + Real.sqrt t) x) := measurableSet_closedBall
  have hr : ∀ z ∉ testing (R + Real.sqrt t) x, ∀ y ∈ testing R x,
      Real.sqrt t / 10 ≤ dist z y := by
    intro z hz y hy
    change ¬dist z x ≤ R + Real.sqrt t at hz
    change dist y x ≤ R at hy
    linarith only [dist_triangle z y x,hy,not_le.mp hz,Real.sqrt_pos.mpr ht]
  have hv := (h.spread hS hT hr).vanish (u:UnitTorusL2) hu
  let v := e.Φ (u:UnitTorusL2)
  have hc : ‖e.Φ‖ ≤ 1 := by
    rw [h.op]
    exact (Screen.CutHeat.of_radius e.pos (by positivity : 0 < Real.sqrt t/20)
      h.measurable h.bound h.inner).contract
  have hp : ‖v‖ ≤ ‖(u:UnitTorusL2)‖ :=
    (e.Φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  have hm : 0 ≤ e.M/t := div_nonneg (by linarith only [e.large]) ht.le
  rw [Screen.correction_inner,Screen.correction_inner,Screen.multiplication_inner,
    Screen.multiplication_inner,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Complex.ofReal_re,Complex.ofReal_re,← mul_sub,abs_mul,abs_of_nonneg hm,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hp 2) hn)) hm
  have hi : Integrable (fun z : UnitTorus => ‖v z‖^2) :=
    (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
  rw [← integral_sub (weighted_integrable p v) (weighted_integrable q v),
    ← complexL2_integral_norm_sq,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul η)
  filter_upwards [hv] with z hz
  rw [← sub_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  by_cases hz' : z ∈ testing (R + Real.sqrt t) x
  · exact mul_le_mul_of_nonneg_right (he z hz') (sq_nonneg _)
  · simp [v,hz hz']

namespace Rule

variable {Z : Type} [MeasurableSpace Z] {β τ N n : ℝ} {s : Setup β}
  (f : Rule Z) (r : Mesh s N τ) (hn : 0 < n) (d : Sample Z)
  {x : UnitTorus} {R η E T : ℝ}

theorem update_error (j : ℕ) {u v : Z} (ht : 0 < T) (he : 0 ≤ η)
    (h : FormError (((f.flow r hn d).layer d j).start.A u)
      (((f.flow r hn d).layer d j).start.A v) T E (testing R x))
    (hp : ∀ z ∈ testing (R + Real.sqrt (r.t (j+1))) x,
      |(f.paint r hn d).m j u z - (f.paint r hn d).m j v z| ≤ η) :
    FormError (((f.flow r hn d).layer d (j+1)).start.A u)
      (((f.flow r hn d).layer d (j+1)).start.A v) T
      (E + s.M*(T/r.t (j+1))*η) (testing R x) := by
  let l := (f.flow r hn d).layer d j
  have h₀ : Screen.Truncated (l.full u) n :=
    ⟨rfl,_,l.measurable,l.range,((f.flow r hn d).dose j).inner,
      ((f.flow r hn d).dose j).outer,rfl⟩
  have hm : 24 ≤ l.M := s.amp
  have hh (ω : Z) : (l.full ω).K = Screen.multiplication ((f.paint r hn d).m j ω) :=
    (f.paint r hn d).full r hn d j ω
  intro g hg
  have hi := correction_error l.time h₀ _ _ he hp g hg
  have hi' := mul_le_mul_of_nonneg_left hi ht.le
  have hM : (l.full u).M = s.M := max_eq_right hm
  have eq : T*((l.full u).M/l.t*η*Screen.mass g) =
      s.M*(T/r.t (j+1))*η*Screen.mass g := by
    rw [hM,show l.t = r.t (j+1) from rfl]
    ring
  rw [Flow.next,l.full_form _ hm,l.full_form _ hm,Screen.Change.add,Screen.Change.add,
    Screen.Change.U,Screen.Change.U,hh,hh,add_sub_add_comm,add_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht.le).trans ?_
  rw [mul_add]
  exact add_le_add (h g hg) (hi'.trans_eq eq)

theorem sum_error (j : ℕ) {u v : Z} (ht : 0 < T)
    (h : AgreeOn (d.A u) (d.A v) x R)
    (e : ℕ → ℝ) (he : ∀ k < j, 0 ≤ e k)
    (hp : ∀ k < j, ∀ z ∈ testing (R + Real.sqrt (r.t (k+1))) x,
      |(f.paint r hn d).m k u z - (f.paint r hn d).m k v z| ≤ e k) :
    FormError (((f.flow r hn d).layer d j).start.A u)
      (((f.flow r hn d).layer d j).start.A v) T
      (∑ k ∈ Finset.range j, s.M*(T/r.t (k+1))*e k) (testing R x) := by
  induction j with
  | zero =>
    intro g hg
    change T * |Screen.form (d.A u) g - Screen.form (d.A v) g| ≤ _
    rw [h g hg,sub_self,abs_zero,mul_zero,Finset.range_zero,Finset.sum_empty,zero_mul]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    exact f.update_error r hn d j ht (he j (Nat.lt_succ_self _))
      (ih (fun k hk => he k (Nat.lt_succ_of_lt hk))
        (fun k hk => hp k (Nat.lt_succ_of_lt hk))) (hp j (Nat.lt_succ_self _))

end Rule
end Critical.Shield
