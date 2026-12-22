import Critical.AlarmPlateCover

/-! Any pointwise continuous limit of the physical rescaled masks gives
a cloud, including after dropping any finite number of the last steps. -/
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


private theorem plate_price {u M a : ℝ} (hm : 0 ≤ M) :
    M / (u*a)^2 ≤ 2*((u/(M+1)*a)^2)⁻¹ := by
  have hp : 0 < M+1 := by positivity
  have hx : M ≤ 2*(M+1)^2 := by nlinarith
  rw [← div_eq_mul_inv]
  field_simp
  exact div_le_div_of_nonneg_right hx (sq_nonneg _)

namespace Sparse

theorem cloud (b : Sparse W v z) (d : ℕ) {μ : ℝ} (hμ : 0 < μ)
    {g : ℕ → Coordinates 4 → ℝ} (hc : ∀ i, Continuous (g i))
    (ht : ∀ i x, Tendsto (fun n => (v n).plate W (b.regular n) (z n) i x) atTop (𝓝 (g i x))) :
    ∃ c : Cloud, c.B = (fun i => g (d+i)) ∧ c.μ = μ := by
  obtain ⟨N,hN⟩ := b.cover
  choose c h using fun i => hN (d+i) (g (d+i)) (ht (d+i))
  let a := shrink q
  let M := q.setup.M
  have ha : 0 < a := shrink_pos q
  have hm : 0 ≤ M := q.setup.nonneg
  have hp : 0 < M+1 := by positivity
  let r := (a*a^d)/(M+1)
  let A := 2*(M+1)/a
  have hpos : ∀ i x, 0 ≤ g i x := fun i x => ge_of_tendsto' (ht i x)
    (fun n => (v n).plate_nonneg (W:=W) (b.regular n) (z n) i x)
  refine ⟨⟨fun i => g (d+i), μ,hμ,fun i => Eventually.of_forall (hpos _),
    fun i => (hc _).aestronglyMeasurable,N,c,⟨a,r,A,ha,shrink_lt q,
      by unfold r; positivity,by unfold A; positivity,?_,?_⟩⟩,rfl,rfl⟩
  · intro i x
    rw [Real.norm_of_nonneg (hpos _ _)]
    refine (le_of_tendsto' (ht (d+i) x)
      (fun n => (v n).plate_bound (W:=W) (b.regular n) (z n) (d+i) x)).trans ?_
    rw [pow_add,← mul_assoc]
    exact plate_price hm
  · intro i x hx
    obtain ⟨j,hj⟩ := h i x hx
    refine ⟨j,Metric.mem_closedBall.mpr (hj.trans (le_of_eq ?_))⟩
    change 2*a^(d+i) = A*(r*a^i)
    rw [pow_add]
    unfold A r
    field_simp
    ring

end Sparse
end Critical.Shield.Alarm
