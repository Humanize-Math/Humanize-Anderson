import Critical.AlarmTestingSeries

/-! A countable dense list suffices for the marked quadratic estimate.
The common bound needed for the passage follows from the actual
gap and smoothing bounds. -/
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

namespace Series
variable {x : Series v z} {α J : ℝ} {a : TestingScale (windows v z)}

theorem perturbed_eq (b : x.Aligned 1 a) (f : EuclideanRealL2) (p : ℕ × ℕ) :
    x.perturbed b.pos.le f p = x.distorted 1 a false p f := by
  rw [b.apply,perturbed]
  rw [Nat.add_comm 1]

private theorem marked_extension (b : x.Aligned 1 a)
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

theorem mark_countable (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop) (ha : 0 < α)
    {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ J) (l : Direct.List)
    (ht : ∀ i, Tendsto (fun p => ‖x.perturbed ha.le (l.probe i).asLp p‖^2)
      rareIteratedLimit (𝓝 (c*‖(l.probe i).asLp‖^2))) : Nonempty (x.Marked J) := by
  have b : x.Aligned 1 (x.testing hp hj 1 ha.le) := ⟨ha,fun _ => rfl⟩
  exact ⟨⟨α,ha.le,c,hc,hu,fun k => marked_extension b hr hc l ht k.asLp⟩⟩

end Series
end Critical.Shield.Alarm

