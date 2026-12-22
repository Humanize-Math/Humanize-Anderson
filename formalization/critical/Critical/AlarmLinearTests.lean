import Critical.AlarmTestingScale

/-! Linear terms in the tested equation, including the reference mass
in the varying charts. The period and reference matrices may tend to
their respective limits without any relation between rates. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

section Pair

theorem dist_re (f g x : UnitTorusL2) :
    dist (⟪f,x⟫_ℂ).re (⟪g,x⟫_ℂ).re ≤ ‖f-g‖*‖x‖ := by
  rw [Real.dist_eq,← Complex.sub_re,← inner_sub_left]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem re_scaled (t : ℝ) (x y : UnitTorusL2) :
    (⟪t • x,y⟫_ℂ).re = t*(⟪x,y⟫_ℂ).re := by
  change (⟪(t:ℂ) • x,y⟫_ℂ).re = _
  rw [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]

end Pair

namespace TestingScale
variable {w : ℕ → Window} (d : TestingScale w) {u : ℕ → UnitTorusDomain}
    {v : EuclideanRealL2} {C : ℝ}

theorem forcing (k : RareWeakPDETest) (f : EuclideanRealL2) :
    Tendsto (fun i => (⟪d.test k i,(w i.2).view.adjoint f⟫_ℂ).re)
      rareIteratedLimit (𝓝 ⟪k.asLp,f⟫_ℝ) := by
  have ht : Tendsto (fun i => ‖d.test k i-(w i.2).view.adjoint k.asLp‖ * ‖f‖)
      rareIteratedLimit (𝓝 0) := by simpa using (d.remove k).norm.mul_const ‖f‖
  refine tendsto_const_nhds.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((iterated_second.eventually (d.ready k)).mono fun i hi => ?_) ht)
  obtain ⟨q,hq,hw,_,_⟩ := hi
  conv_lhs =>
    rw [dist_comm,← hw,real_inner_comm,← Window.lift_pair,← Complex.conj_re ⟪_,(q:UnitTorusL2)⟫_ℂ,
      inner_conj_symm,hq]
  exact (dist_re _ _ _).trans (mul_le_mul_of_nonneg_left ((w i.2).lift_norm f) (norm_nonneg _))

private theorem defect {G : KineticMatrix} (hg : matrixCube G (1/8)) {e : ℝ}
    (hp : 0 ≤ e) (he : matrixCube G e) (i : ℕ × ℕ)
    (k : RareWeakPDETest) {q : UnitTorusDomain}
    (hv : (w i.2).t • bareDomainOperator 1 q = (w i.2).view.adjoint
      (k.negativeLaplacianAsLp + (w i.2).t • k.asLp))
    (hb : (w i.2).t*‖bareDomainOperator 1 q‖ ≤ energy k) :
    let b := w i.2
    let y := b.view.adjoint k.negativeLaplacianAsLp
    ‖d.S i (b.t • (matrixHeat G hg).D q) - y‖ ≤
      4*e*energy k + b.t*‖k.asLp‖ + ‖d.S i y-y‖ := by
  intro b y
  let z := b.t • bareDomainOperator 1 q
  refine (norm_sub_le_norm_sub_add_norm_sub _ (d.S i y) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub]
  refine (d.contract i _).trans ((norm_sub_le_norm_sub_add_norm_sub _ z _).trans
    (add_le_add ?_ ?_))
  · unfold z
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg b.pos.le]
    refine (mul_le_mul_of_nonneg_left (anisotropy hg he hp q) b.pos.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · unfold z y b
    rw [hv,map_add,add_sub_cancel_left,map_smul,norm_smul,Real.norm_of_nonneg (w i.2).pos.le]
    exact mul_le_mul_of_nonneg_left ((w i.2).lift_norm _) (w i.2).pos.le

theorem kinetic {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hn : Tendsto G atTop (𝓝 1)) (ha : ∀ n, (w n).a = matrixHeat (G n) (hg n))
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ ≤ C)
    (hw : ∀ f, Tendsto (fun n => ⟪f,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,v⟫_ℝ))
    (k : RareWeakPDETest) :
    Tendsto (fun i => (w i.2).t * (⟪d.test k i,(w i.2).a.D (u i.2)⟫_ℂ).re)
      rareIteratedLimit (𝓝 ⟪k.negativeLaplacianAsLp,v⟫_ℝ) := by
  obtain ⟨e,he,hc⟩ := cube_error hn
  let y (i : ℕ × ℕ) := (w i.2).view.adjoint k.negativeLaplacianAsLp
  have ht : Tendsto (fun i : ℕ × ℕ =>
    (4*e i.2*energy k + (w i.2).t*‖k.asLp‖ + ‖d.S i (y i)-y i‖)*C)
    rareIteratedLimit (𝓝 0) := by
    simpa only [y,mul_zero,zero_mul,zero_add,norm_zero,Function.comp_def] using
      (((((he.comp iterated_second).const_mul 4).mul_const (energy k)).add
        ((d.vanishing.comp iterated_second).mul_const ‖k.asLp‖)).add
          (d.remove_all k.negativeLaplacianAsLp).norm).mul_const C
  have hh : Tendsto (fun i => (⟪y i,(u i.2:UnitTorusL2)⟫_ℂ).re) rareIteratedLimit
      (𝓝 ⟪k.negativeLaplacianAsLp,v⟫_ℝ) := by
    simp only [y,Window.lift_pair]
    exact (hw k.negativeLaplacianAsLp).comp iterated_second
  refine hh.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((iterated_second.eventually (d.ready k)).mono fun i hi => ?_) ht)
  obtain ⟨q,hq,_,hv,hb⟩ := hi
  rw [dist_comm,test,← hq,S,smooth_move,← re_scaled,← LinearMapClass.map_smul_of_tower,ha]
  refine (dist_re _ _ _).trans (mul_le_mul ?_ (hu _) (norm_nonneg _) ?_)
  · exact d.defect (hg _) (hc _).1 (hc _).2 i k hv hb
  · have := (hc i.2).1
    have := (w i.2).pos
    unfold energy
    positivity

end TestingScale
end Critical.Shield.Alarm

