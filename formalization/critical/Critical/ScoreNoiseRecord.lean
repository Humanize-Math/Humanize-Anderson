import Critical.ScoreNoiseLine
import Critical.ScoreNoiseTranslation

/-!
# Recursively shifted white-noise observations

An insertion can use an arbitrary family of real observations at each
layer. The translation at layer j is evaluated at the already shifted
record of the first j layers.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000

abbrev State (I : Type*) (j : ℕ) := (Fin j → I → ℝ) × ℝ

variable {T I : Type*} [MeasurableSpace T] {j n : ℕ} {R : ℝ}
  {P : ProbabilityMeasure T} {v : ℝ≥0}

def append (s : State I j) (y : I → ℝ) : State I (j+1) :=
  (Fin.snoc s.1 y,s.2)

theorem measurable_append :
    Measurable (Function.uncurry (append (I := I) (j := j))) := by
  refine Measurable.prodMk ?_ measurable_fst.snd
  refine measurable_pi_lambda _ fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa only [append, Fin.snoc_last] using
      (measurable_snd (α := State I j) (β := I → ℝ))
  | cast i =>
    simp only [append,Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst.fst

structure Protocol (I : Type*) (n : ℕ) (R : ℝ) where
  test : ℕ → I → RealTorusL2
  m : ∀ j, State I j → RealTorusL2
  h : ∀ j, State I j → RealTorusL2
  mean : ∀ j < n, Measurable (m j)
  direction : ∀ j < n, Measurable (h j)
  bound : ∀ j < n, ∀ s, ‖h j s‖ ≤ R
  curve : ∀ j < n, ∀ x, IntegralCurve (fun t => m j (x,t)) (fun t => h j (x,t))

namespace Protocol
variable (d : Protocol I n R)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T))

def collect (j : ℕ) (x : (Fin j → T) × ℝ) : State I j :=
  (fun i => observe W (d.test i) (x.1 i),x.2)

theorem measurable_collect (j : ℕ) : Measurable (d.collect W j) :=
  (measurable_pi_lambda _ fun i : Fin j => (observe_measurable W (d.test i)).comp
    ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd

def line : Line T n R where
  m j := d.m j ∘ d.collect W j
  h j := d.h j ∘ d.collect W j
  mean j hj := (d.mean j hj).comp (d.measurable_collect W j)
  direction j hj := (d.direction j hj).comp (d.measurable_collect W j)
  bound j hj x t := d.bound j hj (d.collect W j (x,t))
  curve j hj x := d.curve j hj (fun i => observe W (d.test i) (x i))

def fixed (j : ℕ) (z : Space T) : State I j :=
  d.collect W j (past j z.1,z.2)

def displaced : ∀ j, Space T → State I j
  | 0 => d.fixed W 0
  | j+1 => fun z => append (displaced j z)
      (translate W (d.test j) (d.m j (displaced j z)) (z.1 j))

theorem fixed_measurable (j : ℕ) : Measurable[history T (j+1)] (d.fixed W j) :=
  (d.measurable_collect W j).comp (prior j)

theorem displaced_measurable {j : ℕ} (hj : j ≤ n) :
    Measurable[history T (j+1)] (d.displaced W j) := by
  induction j with
  | zero => exact d.fixed_measurable W 0
  | succ j ih =>
    have h := (ih (Nat.le_of_succ_le hj)).mono ((history T).mono (Nat.le_succ (j+1))) le_rfl
    have hz : Measurable[history T (j+1+1)] (fun z : Space T => z.1 j) :=
      Measurable.of_comap_le (reveal (some j))
    exact measurable_append.comp (h.prodMk ((translate_measurable W (d.test j)).comp
      (((d.mean j hj).comp h).prodMk hz)))

theorem fixed_succ (j : ℕ) (z : Space T) :
    d.fixed W (j+1) z = append (d.fixed W j z) (observe W (d.test j) (z.1 j)) := by
  refine Prod.ext ?_ rfl
  funext i
  induction i using Fin.lastCases with
  | last => simp only [append,Fin.snoc_last]; rfl
  | cast i => simp only [append,Fin.snoc_castSucc]; rfl

theorem displacement (j : ℕ) (z : Space T) (i : I) :
    (d.displaced W (j+1) z).1 (Fin.last j) i =
      W.evaluate (d.test j i) (z.1 j) + ⟪d.m j (d.displaced W j z),d.test j i⟫_ℝ := by
  rw [displaced]
  simp only [append, Fin.snoc_last,translate]

end Protocol
end Critical.ScoreNoise
