import Critical.AlarmTestingMarked

/-! The J estimate with both limits written separately. Select weak
limits of the smoothed marked operators at each fixed relative level.
Density and real polarization identify the outer limit, retaining the
specified scalar c from the marked estimates. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 1800000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable {x : Series v z} {α J : ℝ} {a : TestingScale (windows v z)}

set_option maxRecDepth 3500

theorem select_marks (x : Series v z)
    (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop) (ha : 0 < α) :
    ∃ (ρ : ℕ → ℕ) (D : ℕ → RealOp), StrictMono ρ ∧ ∀ j f g,
      Tendsto (fun n => ⟪x.perturbed ha.le f (j,ρ n),x.perturbed ha.le g (j,ρ n)⟫_ℝ)
        atTop (𝓝 ⟪f,D j g⟫_ℝ) := by
  classical
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  let a := x.testing hp hj 1 ha.le
  let U (j n : ℕ) := x.distorted 1 a false (j,n)
  let V (j n : ℕ) : RealOp := (U j n).adjoint ∘L U j n
  let C := Medium.ceiling a.α (10*q.setup.δ)
  have b : x.Aligned 1 a := ⟨ha,fun _ => rfl⟩
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hc := Medium.ceiling_nonneg b.pos hd
  have hU (j : ℕ) : ∀ᶠ n in atTop, ‖U j n‖ ≤ C := by
    filter_upwards [a.vanishing.eventually (gt_mem_nhds zero_lt_one)] with n hn
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro f
    let y := (x.track n).medium (1+j)
    obtain ⟨G,hG,hk,_⟩ := (hr n).reference ((v n).j-(1+j))
    have hs : ((x.track n).level (1+j)).s ≤ 1 := ((x.track n).prior _).trans hn.le
    rw [show U j n = x.distorted 1 a false (j,n) from rfl,b.apply]
    exact (y.test_uniform hG (hk.trans (matrixKinetic_eq_heat hG)) hd b.pos hs _).trans
      (mul_le_mul_of_nonneg_left ((windows v z n).lift_norm f) hc)
  let Y (j n : ℕ) := if ‖U j n‖ ≤ C then V j n else 0
  have hy (j n : ℕ) : ‖Y j n‖ ≤ C^2 := by
    unfold Y
    split
    · rename_i h
      refine ((U j n).adjoint.opNorm_comp_le (U j n)).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map,← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h _
    · rw [norm_zero]
      exact sq_nonneg _
  obtain ⟨ρ,D,hρ,hh⟩ := exists_weak_operator_family_subsequence_real
    (fun _ => C^2) (fun _ => sq_nonneg _) Y hy
  refine ⟨ρ,D,hρ,fun j f g => ((hh j).2 f g).congr' ?_⟩
  filter_upwards [hρ.tendsto_atTop.eventually (hU j)] with n hn
  unfold Y V
  rw [if_pos hn,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  exact congrArg₂ (fun u v : UnitTorusL2 => ⟪u,v⟫_ℝ) (perturbed_eq b f (j,ρ n)).symm (perturbed_eq b g (j,ρ n)).symm

private theorem extend_marks (b : x.Aligned 1 a)
    (hr : ∀ n, (v n).p.Origin W φ L B) {c : ℝ} (hc : 0 ≤ c)
    (l : Direct.List) (ht : ∀ i, Tendsto (fun p =>
      ‖x.perturbed b.pos.le (l.probe i).asLp p‖^2) rareIteratedLimit (𝓝 (c*‖(l.probe i).asLp‖^2)))
    (f : EuclideanRealL2) :
    Tendsto (fun p => ‖x.perturbed b.pos.le f p‖^2) rareIteratedLimit (𝓝 (c*‖f‖^2)) := by
  let C := Medium.ceiling a.α (10*q.setup.δ)
  have hC : 0 ≤ C := Medium.ceiling_nonneg b.pos (mul_pos (by norm_num) q.setup.pos)
  suffices hh : Tendsto (fun p => ‖x.distorted 1 a false p f‖) rareIteratedLimit
      (𝓝 (Real.sqrt c*‖f‖)) by
    simpa only [perturbed_eq b,mul_pow,Real.sq_sqrt hc] using hh.pow 2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < C+Real.sqrt c+1 := by positivity
  obtain ⟨i,hi⟩ := l.dense.exists_dist_lt f (div_pos (half_pos hε) hd)
  let g := (l.probe i).asLp
  change dist f g < _ at hi
  rw [dist_eq_norm,lt_div_iff₀ hd,mul_comm,add_mul,add_mul,one_mul] at hi
  have hh : Tendsto (fun p => ‖x.distorted 1 a false p g‖) rareIteratedLimit
      (𝓝 (Real.sqrt c*‖g‖)) := by
    simpa only [perturbed_eq b,Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hc] using (ht i).sqrt
  filter_upwards [b.size hr,Metric.tendsto_nhds.mp hh _ (half_pos hε)] with p hp ht'
  let A := x.distorted 1 a false p
  have hu : dist ‖A f‖ ‖A g‖ ≤ C*‖f-g‖ := by
    rw [Real.dist_eq]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact A.le_of_opNorm_le hp _
  have hv : dist (Real.sqrt c*‖g‖) (Real.sqrt c*‖f‖) ≤ Real.sqrt c*‖f-g‖ := by
    rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)
  exact (dist_triangle ‖A f‖ ‖A g‖ _).trans_lt ((add_le_add hu
    ((dist_triangle _ (Real.sqrt c*‖g‖) _).trans (add_le_add ht'.le hv))).trans_lt
    (by linarith only [hi,norm_nonneg (f-g)]))

theorem marked_pair_limit
    (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop) (ha : 0 < α)
    {c : ℝ} (hc : 0 ≤ c) (l : Direct.List)
    (ht : ∀ i, Tendsto (fun p => ‖x.perturbed ha.le (l.probe i).asLp p‖^2)
      rareIteratedLimit (𝓝 (c*‖(l.probe i).asLp‖^2)))
    {D : ℕ → RealOp} (hd : ∀ j f g,
      Tendsto (fun n => ⟪x.perturbed ha.le f (j,n),x.perturbed ha.le g (j,n)⟫_ℝ)
        atTop (𝓝 ⟪f,D j g⟫_ℝ)) (f g : EuclideanRealL2) :
    Tendsto (fun j => ⟪f,D j g⟫_ℝ) atTop (𝓝 (c*⟪f,g⟫_ℝ)) := by
  have b : x.Aligned 1 (x.testing hp hj 1 ha.le) := ⟨ha,fun _ => rfl⟩
  let U := x.distorted 1 (x.testing hp hj 1 ha.le) false
  have hu (e : EuclideanRealL2) : Tendsto (fun p => ‖U p e‖^2)
      rareIteratedLimit (𝓝 (c*‖e‖^2)) := by
    simpa only [perturbed_eq b] using extend_marks b hr hc l ht e
  apply iterated_outer (a := fun p => ⟪x.perturbed ha.le f p,x.perturbed ha.le g p⟫_ℝ)
    (fun j => hd j f g)
  have h := (((hu (f+g)).sub (hu f)).sub (hu g)).div_const 2
  rw [norm_add_sq_real,show (c*(‖f‖^2 + 2*⟪f,g⟫_ℝ + ‖g‖^2)-c*‖f‖^2-c*‖g‖^2)/2 =
    c*⟪f,g⟫_ℝ by ring] at h
  refine h.congr' (.of_forall fun p => ?_)
  rw [map_add,norm_add_sq_real]
  change _ = ⟪x.perturbed b.pos.le f p,x.perturbed b.pos.le g p⟫_ℝ
  rw [perturbed_eq b,perturbed_eq b]
  unfold U
  ring

end Series
end Critical.Shield.Alarm