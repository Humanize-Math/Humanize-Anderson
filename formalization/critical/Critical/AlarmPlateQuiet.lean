import Critical.AlarmPlateSelect

/-! Selection on any deterministic branch on which the auxiliary noise
decays. Scalar prefactors and spatial profiles are extracted together. -/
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


namespace Visit
variable (b : Visit (law P : Measure (Space Ω)) scope) (hv : Regular b.p)

theorem prev_valid (i : ℕ) : b.prev i + 1 ≤ b.p.r.k :=
  Nat.succ_le_succ (Nat.sub_le _ _) |>.trans b.inside

theorem cellRadius_le (i : ℕ) : b.cellRadius i ≤ 1 :=
  Real.sqrt_le_one.mpr (b.p.r.unit _ (b.prev_valid i))

def offsetField (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ω : Space Ω) (i : ℕ) :=
  m.input W b.p.r ⌊b.p.i.length⌋₊ (b.prev i) ω

def testField (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hv : Regular b.p) (i : ℕ) :=
  let n : ℝ := ⌊b.p.i.length⌋₊
  let hn : 0 < n := by unfold n; exact_mod_cast Nat.floor_pos.mpr hv.large.le
  let f := m.rule W b.p.r b.p.a n
  m.test b.p.r b.p.a n (b.prev i) (f.state b.p.r hn (b.p.pre 0) (b.prev i))

def sensor (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hv : Regular b.p) (ω : Space Ω) (i : ℕ) (x : Coordinates 4) :=
  if i < b.j then
    (b.testField W hv i).smooth m.d (b.cellRadius_pos i) ω (b.chart x)
  else 0

def factor (i : ℕ) :=
  if i < b.j then q.setup.M * (b.time / b.p.r.t (b.prev i+1)) else 0

theorem factor_range (i : ℕ) : b.factor i ∈ Set.Icc (0:ℝ)
    (q.setup.M / (shrink q*shrink q^i)^2) := by
  have ha := shrink_pos q
  have hm := q.setup.nonneg
  have hh : 0 < b.time := b.p.r.pos _
  unfold factor
  split
  · rename_i hi
    refine ⟨mul_nonneg hm (div_pos hh (b.p.r.pos _)).le,?_⟩
    rw [← mul_div_assoc,div_le_div_iff₀ (b.p.r.pos _) (by positivity),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hm
    have he := pow_le_pow_left₀ (mul_nonneg b.radius_pos.le (by positivity)) (b.cellRadii hi).1 2
    rw [mul_pow,radius,Real.sq_sqrt hh.le,cellRadius,Real.sq_sqrt (b.p.r.pos _).le] at he
    exact he
  · exact ⟨le_rfl,by positivity⟩

theorem sensor_range (ω : Space Ω) (i : ℕ) (x : Coordinates 4) :
    b.sensor W hv ω i x ∈ Set.Icc (0:ℝ) 1 := by
  unfold sensor
  split
  · exact smooth_range _ _ _ _ _
  · exact ⟨le_rfl,zero_le_one⟩

theorem plate_sensor (ω : Space Ω) (i : ℕ) (x : Coordinates 4) :
    b.plate W hv ω i x = b.factor i *
      ψ (b.sensor W hv ω i x + j₀ (b.offsetField W ω i (b.chart x))) := by
  unfold plate factor sensor
  split
  · rfl
  · rw [zero_mul]

end Visit

def Quiet (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (z : ℕ → Space Ω) : Prop :=
  ∀ i, Tendsto (fun n => ‖(v n).offsetField W (z n) i‖) atTop (𝓝 0)

structure Plates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (z : ℕ → Space Ω)
    (g : ℕ → Coordinates 4 → ℝ) : Prop extends Sparse W v z where
  continuous : ∀ i, Continuous (g i)
  limit : ∀ i x, Tendsto (fun n => (v n).plate W (regular n) (z n) i x) atTop (𝓝 (g i x))

namespace Sparse
variable (b : Sparse W v z)

theorem sensor_lip (i : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n x y,
    |(v n).sensor W (b.regular n) (z n) i x - (v n).sensor W (b.regular n) (z n) i y| ≤
      K * dist x y := by
  obtain ⟨C,hC,h⟩ := smooth_lip (Z:=Space Ω) m.d
  have ha := shrink_pos q
  refine ⟨C/(shrink q*shrink q^i),by positivity,?_⟩
  intro n x y
  unfold Visit.sensor
  split
  · rename_i hi
    refine (h ((v n).cellRadius_pos i) ((v n).cellRadius_le i) _ _ _ _).trans ?_
    have ht := dist_rareRoughCellProjection_le (v n).radius_pos.le (v n).site.z x y
    have hw := (v n).cellRadius_pos i
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C/(v n).cellRadius i)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hw (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((v n).cellRadii hi).1 hC
  · rw [sub_self,abs_zero]
    positivity

include b in
theorem sub {ρ : ℕ → ℕ} (hρ : StrictMono ρ) : Sparse W (v ∘ ρ) (z ∘ ρ) := by
  obtain ⟨K,hK⟩ := b.bounded
  exact ⟨fun n => b.regular (ρ n), b.large.comp hρ.tendsto_atTop,
    b.small.comp hρ.tendsto_atTop, K,hρ.tendsto_atTop.eventually hK⟩

include b in
theorem select (hq : Quiet W v z) :
    ∃ (ρ : ℕ → ℕ) (g : ℕ → Coordinates 4 → ℝ),
      StrictMono ρ ∧ Plates W (v ∘ ρ) (z ∘ ρ) g := by
  obtain ⟨ρ,T,r,hρ,hT,hS,hr⟩ := select_decisions
    (S:=fun n => (v n).sensor W (b.regular n) (z n)) (r:=fun n => (v n).factor)
    (fun n => (v n).sensor_range (b.regular n) (z n)) b.sensor_lip
    (fun i => ⟨_,fun n => (v n).factor_range i⟩)
  refine ⟨ρ,fun i x => r i * ψ (T i x + j₀ 0), hρ, b.sub hρ,
    fun i => continuous_const.mul (ψ_smooth.continuous.comp ((hT i).add continuous_const)),?_⟩
  intro i x
  have hu : Tendsto (fun n => (v (ρ n)).offsetField W (z (ρ n)) i ((v (ρ n)).chart x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ContinuousMap.norm_coe_le_norm _ _)
      ((hq i).comp hρ.tendsto_atTop)
  simp_rw [Visit.plate_sensor]
  exact (hr i).mul (ψ_smooth.continuous.continuousAt.tendsto.comp
    ((hS i x).add (j₀_smooth.continuous.continuousAt.tendsto.comp hu)))

end Sparse
end Critical.Shield.Alarm
