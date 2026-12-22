import Critical.ModulationSum
import Critical.ModulationWaves

/-! The tested insertion estimate for the entire realized history. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modCollectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modCollectTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def trialFee (a v : ℝ) := a+4*(2*a*v)

theorem collected {n : ℕ} {l : ℝ} {T : ℕ → Ω → Op}
    (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hi : i.ε * φ.radius < 1 / 2) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (ha : A = amplitudeSq i y.S γ)
    (hc : SparseShifts P (shift (-k)) X (Real.sqrt y.S) a)
    (hl : ∀ j < n, SparseShifts P (shift (-k)) (T j) (Real.sqrt y.S) l)
    (he : ∀ z, (y.S:ℂ) • (y.bare z-freeNoise φ W i γ z+massDrift c) =
      X z - ∑ j ∈ Finset.range n, T j z)
    (hf : trialFee a (waveFactor φ*Real.sqrt A) + n*trialFee l (waveFactor φ*Real.sqrt A)
      ≤ A^2) :
    Checks k φ W i y (Real.sqrt y.S) (waveFactor φ*Real.sqrt A) (A^2/y.S)
      (doubleFactor φ*A/y.S) γ c := by
  let V (z) := y.a.shortGreen y.s*freeNoise φ W i γ z
  have hw := waves k φ W i y (-k) h hy hi (negative_small k hk) ha
  have hr := Real.sqrt_nonneg y.S
  have hu := TestedShifts.range (Z := fun j z => T j z*(1+V z))
    (n := n) (fun j hj => (hl j hj).trial k hw hr)
  have ht := ((hc.trial k hw hr).sub hu).mono hr hf
  refine checks_of_insertion k φ W i y h hy hi hk ha (TestedShifts.unscale y.positive ?_)
  simp only [← smul_mul_assoc,he,sub_mul,Finset.sum_mul]
  exact ht

theorem trial_price {v a b n : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hu : A ≤ 1) (h₁ : 2*((1+8*v)^2*a) ≤ A^4/2)
    (h₂ : 2*(n^2*(((1+8*v)*8000000)^2*b)) ≤ A^4/2) :
    trialFee (Real.sqrt a) (v*Real.sqrt A) +
      n*trialFee (8000000*Real.sqrt b) (v*Real.sqrt A) ≤ A^2 := by
  have he (z : ℝ) (hz : 0 ≤ z) : trialFee z (v*Real.sqrt A) ≤ (1+8*v)*z := by
    have hh : Real.sqrt A ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by rwa [one_pow]⟩
    unfold trialFee
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hv hz)]
  refine (add_le_add (he _ (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (he _ (by positivity)) hn)).trans ?_
  have h₃ : ((1+8*v)*Real.sqrt a)^2 = (1+8*v)^2*a := by rw [mul_pow,Real.sq_sqrt ha]
  have h₄ : (n*((1+8*v)*(8000000*Real.sqrt b)))^2 =
      n^2*(((1+8*v)*8000000)^2*b) := by
    rw [← mul_assoc (1+8*v),mul_pow,mul_pow,Real.sq_sqrt hb]
  apply le_of_sq_le_sq _ (sq_nonneg _)
  linarith only [h₁,h₂,h₃,h₄,sq_nonneg ((1+8*v)*Real.sqrt a-n*((1+8*v)*(8000000*Real.sqrt b)))]

end Critical.Trajectory.FirstContact.Outer.Modulation
