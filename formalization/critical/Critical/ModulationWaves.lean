import Critical.ModulationResponse

/-! The free and twice-tested parts of both trial bounds, uniformly
in the ten measurement directions. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modWavesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modWavesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

variable {Q : KineticMatrix}

def waveFactor (φ : UnitTorusMollifier) := 1024*Real.sqrt (energyPrice φ)
def doubleFactor (φ : UnitTorusMollifier) := Real.sqrt (noiseCost φ)*waveFactor φ

theorem waves (l : I) (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hi : i.ε * φ.radius < 1 / 2)
    (hl : squareSum (periodicFrequency 1 l) ≤ 128)
    (ha : A = amplitudeSq i y.S γ) :
    Waves W (shift l) (torusOperatorMode 1 k)
      (fun z => y.a.shortGreen y.s * freeNoise φ W i γ z) (Real.sqrt y.S)
      (waveFactor φ*Real.sqrt A) := by
  have hh := translated_short y h hy
  have hu := short_bound l y h hy hl le_rfl
  have he (z) (Y : Op) : bracket (shift l) (Y * freeNoise φ W i γ z) =
      bracket (shift l) Y * freeNoise φ W i γ z := by
    rw [bracket_mul,free_commutes,mul_zero,add_zero]
  have ht := y.positive
  have hn : 0 ≤ energyPrice φ := sq_nonneg _
  have hn' : 0 ≤ γ^2*(energyPrice φ/i.ε^4) := by positivity
  have hx : 1024*y.S*Real.sqrt (γ^2*(energyPrice φ/i.ε^4)) =
      waveFactor φ*Real.sqrt A := by
    have ha₀ : 0 ≤ A := by rw [ha,amplitudeSq]; positivity
    unfold waveFactor
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hn',mul_pow (1024*_),Real.sq_sqrt ha₀,
      mul_pow (1024:ℝ) (Real.sqrt _),Real.sq_sqrt hn,ha,amplitudeSq]
    ring
  constructor
  · rw [← hx]
    exact atom k φ W i hh hu.zero hi γ
  · simp only [he]
    rw [← hx,← mul_assoc]
    exact atom k φ W i (hh.next l) hu.one hi γ
  · simp only [double,he]
    rw [← hx,← mul_assoc]
    exact atom k φ W i (hh.twice l) hu.two hi γ

theorem checks_of_insertion (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hi : i.ε * φ.radius < 1 / 2) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (ha : A = amplitudeSq i y.S γ)
    (hx : TestedShifts P (shift (-k)) (torusOperatorMode 1 k)
      (fun z => (y.bare z-freeNoise φ W i γ z+massDrift c)*
        (1+y.a.shortGreen y.s*freeNoise φ W i γ z)) (Real.sqrt y.S) a) :
    Checks k φ W i y (Real.sqrt y.S) (waveFactor φ*Real.sqrt A) a
      (doubleFactor φ*A/y.S) γ c := by
  have hv := waves k φ W i y (-k) h hy hi (negative_small k hk) ha
  refine ⟨hv.test,hx,?_⟩
  have hp : 0 ≤ A := by rw [ha,amplitudeSq]; positivity
  have he : Real.sqrt (noiseCost φ)*Real.sqrt A/y.S*(waveFactor φ*Real.sqrt A) =
      doubleFactor φ*A/y.S := by
    unfold doubleFactor
    calc
      _ = Real.sqrt (noiseCost φ)*waveFactor φ*(Real.sqrt A)^2/y.S := by ring
      _ = _ := by rw [Real.sq_sqrt hp]
  rw [← he]
  exact hv.multiply h hi y.positive ha

end Critical.Trajectory.FirstContact.Outer.Modulation
