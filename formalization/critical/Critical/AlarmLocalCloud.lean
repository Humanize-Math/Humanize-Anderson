import Critical.AlarmLocalCells

/-! No proportionality to a deterministic limiting mask is required.
The density is determined separately for each weak solution. -/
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


variable {l : Filter (ℕ × ℕ)} [NeBot l]

theorem Sparse.sources (b : Sparse W v z) (hl : l ≤ rareIteratedLimit)
    (u : EuclideanRealL2) (y : ℕ → EuclideanRealL2) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (ho : ∀ i, LocalOrder u (y i) (C/(shrink q*shrink q^(d+i))^2))
    (hs : ∀ i, Sees b l (d+i) (y i)) :
    ∃ c : Cloud, ∀ k i, c.charge u k i = ⟪k.asLp,y i⟫_ℝ := by
  obtain ⟨N,hN⟩ := b.limits hl
  choose centre hc using fun i => hN (d+i) (y i) (hs i)
  choose Y hm hy hh he using fun i => (ho i).supported (centre i) _ (hc i)
  let a := shrink q
  have ha : 0 < a := shrink_pos q
  have hp : 0 < C+1 := by positivity
  let r := (a*a^d)/(C+1)
  let A := 4*(C+1)/a
  refine ⟨⟨Y,1,zero_lt_one,fun i => Eventually.of_forall fun x => (hy i x).1,
    fun i => (hm i).aestronglyMeasurable,N,centre,⟨a,r,A,ha,shrink_lt q,
      by unfold r; positivity,by unfold A; positivity,?_,?_⟩⟩,?_⟩
  · intro i x
    rw [Real.norm_of_nonneg (hy i x).1]
    refine (hy i x).2.trans ?_
    change C/(a*a^(d+i))^2 ≤ 2*((r*a^i)^2)⁻¹
    rw [pow_add,← mul_assoc]
    have hx : C ≤ 2*(C+1)^2 := by nlinarith
    unfold r
    rw [← div_eq_mul_inv]
    field_simp
    exact div_le_div_of_nonneg_right hx (sq_nonneg _)
  · intro i x hx
    obtain ⟨j,hj⟩ := hh i x hx
    refine ⟨j,Metric.mem_closedBall.mpr (hj.trans (le_of_eq ?_))⟩
    change 4*a^(d+i) = A*(r*a^i)
    rw [pow_add]
    unfold A r
    field_simp
    ring
  · intro k i
    change 1 * (∫ x, k.value x * Y i x * u x) = _
    rw [one_mul,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he i,(MemLp.coeFn_toLp _ : ⇑k.asLp =ᵐ[volume] k.value)] with x hx hk
    change k.asLp x = k.value x at hk
    rw [RCLike.inner_apply',RCLike.conj_to_real,hk,mul_assoc,hx]

end Critical.Shield.Alarm
