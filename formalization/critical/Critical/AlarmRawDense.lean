import Critical.AlarmRawPair

/-! Extend convergence on the countable probe family one argument
at a time. At each extension the fixed smooth factor makes multiplication
of the limiting potential an L² vector. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Direct
variable {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω}

def charge (h : EuclideanRealL2) (k : RareWeakPDETest) (g : EuclideanRealL2) :=
  ∫ y, h y*k.value y*g y

theorem charge_continuous (h : EuclideanRealL2) (k : RareWeakPDETest) :
    Continuous (charge h k) := by
  obtain ⟨C,hC⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  have hm : MemLp (fun y => h y*k.value y) 2 volume := by
    refine (Lp.memLp h).of_le_mul (c := C)
      ((Lp.aestronglyMeasurable h).mul k.smooth.continuous.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  let u := hm.toLp _
  have he : charge h k = fun g => ⟪u,g⟫_ℝ := by
    funext g
    rw [charge,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [RCLike.inner_apply',RCLike.conj_to_real]
    exact congrArg (· * g y) hy.symm
  rw [he]
  exact continuous_const.inner continuous_id

theorem charge_prod (k g : RareWeakPDETest) (h : EuclideanRealL2) :
    charge h k g.asLp = ⟪(prod k g).asLp,h⟫_ℝ := by
  rw [charge,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(MemLp.coeFn_toLp _ : ⇑g.asLp =ᵐ[volume] g.value),
    (MemLp.coeFn_toLp _ : ⇑(prod k g).asLp =ᵐ[volume] (prod k g).value)] with x hy hz
  change g.asLp x = g.value x at hy
  change (prod k g).asLp x = k.value x*g.value x at hz
  rw [RCLike.inner_apply',RCLike.conj_to_real,hy,hz]
  ring

theorem pair_swap (u y : EuclideanRealL2) : pair b ω u y = pair b ω y u := by
  let k := (b.site.window ω).view.adjoint
  let d := b.p.pre 0
  have he := d.symm ω (k u) (k y)
  simp only [pair,inner_neg_right,Complex.neg_re]
  congr 2
  rw [← he,← Complex.conj_re ⟪k y,d.V ω (k u)⟫_ℂ,inner_conj_symm]

theorem pair_sub (u y w : EuclideanRealL2) :
    pair b ω u (y-w) = pair b ω u y-pair b ω u w := by
  simp only [pair,map_sub,neg_sub,inner_sub_right,inner_neg_right,Complex.neg_re,Complex.sub_re]
  ring

theorem pair_bound (u y : EuclideanRealL2) {C : ℝ} (hc : b.time * ‖(b.p.pre 0).V ω‖ ≤ C) :
    |pair b ω u y| ≤ C*‖u‖*‖y‖ := by
  let w := b.site.window ω
  let T := (b.p.pre 0).V ω
  have ht : 0 < b.time := w.pos
  rw [pair,abs_mul,abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)) ht.le).trans ?_
  rw [norm_neg]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (w.lift_norm u) ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (w.lift_norm y) (norm_nonneg _))) (norm_nonneg _)
      (norm_nonneg _)) ht.le).trans ?_
  rw [mul_left_comm ‖u‖,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _)

theorem extend (a : List) {C : ℝ}
    (hc : ∀ᶠ n in atTop, (v n).time * ‖((v n).p.pre 0).V (z n)‖ ≤ C)
    (k : RareWeakPDETest) (h : EuclideanRealL2)
    (hh : ∀ i, Tendsto (fun n => pair (v n) (z n) k.asLp (a.probe i).asLp) atTop
      (𝓝 (charge h k (a.probe i).asLp))) (y : EuclideanRealL2) :
    Tendsto (fun n => pair (v n) (z n) k.asLp y) atTop (𝓝 (charge h k y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (charge_continuous h k).continuousAt (ε/3) hp
  have hC : 0 ≤ C := by
    obtain ⟨n,hn⟩ := hc.exists
    exact (mul_nonneg ((v n).p.r.pos ((v n).j+1)).le (norm_nonneg _)).trans hn
  obtain ⟨i,hi⟩ := a.dense.exists_dist_lt y
    (lt_min hδ (div_pos hp (by positivity : 0 < C*‖k.asLp‖+1)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hi
  rw [dist_comm] at h₁
  have ha := hd h₁
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at h₂
  filter_upwards [hc,Metric.tendsto_nhds.mp (hh i) _ hp] with n hn hm
  let q := (a.probe i).asLp
  let F := pair (v n) (z n) k.asLp
  have hd : dist (F y) (F q) < ε/3 := by
    rw [Real.dist_eq]
    unfold F
    rw [← pair_sub]
    refine (pair_bound _ _ hn).trans_lt ?_
    change ‖y-q‖*(C*‖k.asLp‖+1) < ε/3 at h₂
    linarith only [h₂,norm_nonneg (y-q)]
  exact (dist_triangle (F y) (F q) (charge h k y)).trans_lt
    ((add_lt_add hd ((dist_triangle _ (charge h k q) _).trans_lt (add_lt_add hm ha))).trans_eq
      (by ring))

end Direct
end Critical.Shield.Alarm
