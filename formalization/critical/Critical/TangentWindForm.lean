import Critical.TangentWindGrowth

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth.Wind
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovWindFormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "X" => PAM4D.Coordinates 4
variable {n p q : ℕ} {a b c r s w : ℝ} {f g : X → ℝ} {Q G : KineticMatrix}

theorem Step.along {v : X} (h : Step v f g) (x : X) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x+r • v)) (g (x+t • v)) t := by
  have hh : HasDerivAt (fun r : ℝ => f (x+t • v+r • v)) (g (x+t • v)) (t-t) :=
    by rw [sub_self];exact h _
  have hx := hh.comp t (h := fun r => r-t) ((hasDerivAt_id' t).sub_const t)
  simpa only [Function.comp_def,add_assoc x,← add_smul,add_sub_cancel,mul_one] using hx

theorem Growth.const (n p : ℕ) {b : ℝ} (h : |b| ≤ c) :
    Growth p n c (fun _ => b) := by
  have hb := (abs_nonneg _).trans h
  induction n generalizing c b with
  | zero =>
    exact ⟨hb,fun x => h.trans (le_mul_of_one_le_right hb (one_le_pow₀ (unit x)))⟩
  | succ n ih =>
    refine ⟨(ih h hb).base,fun v => ⟨fun _ => 0,fun _ => hasDerivAt_const _ _,?_⟩⟩
    exact ih (by rw [abs_zero]; exact mul_nonneg hb (nn v)) (mul_nonneg hb (nn v))

theorem Growth.coord (n : ℕ) (i : Fin 4) : Growth 1 n 1 (fun x => x i) := by
  have hb : ∀ x : X, |x i| ≤ 1*weight x^1 := by
    intro x
    have hh := Finset.single_le_sum (f:=fun j => (x j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
    simp only [one_mul,pow_one,weight,squareSum]
    change (x i)^2 ≤ ∑ j : Fin 4, (x j)^2 at hh
    rw [abs_le]
    constructor <;> nlinarith only [hh,sq_nonneg (x i-1),sq_nonneg (x i+1),sq_nonneg (x i)]
  cases n with
  | zero => exact ⟨zero_le_one,hb⟩
  | succ n =>
    refine ⟨⟨zero_le_one,hb⟩,fun v => ⟨fun _ => v i,fun x => ?_,Growth.const n 1 ?_⟩⟩
    · simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using
        (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))
    · rw [one_mul]
      exact Finset.single_le_sum (f:=fun j => |v j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)

theorem Growth.sum {J : Type} (s : Finset J) (F : J → X → ℝ)
    (h : ∀ i, Growth p n c (F i)) : Growth p n (s.card*c) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Growth.const n p (b:=0) (c:=0) (by simp)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
    exact ((h i).add ih).mono (le_of_eq (by ring)) le_rfl

theorem Growth.form (n : ℕ) (h : ∀ i j, |G i j| ≤ c) :
    Growth 2 n (16*(2:ℝ)^n*c) (matrixForm G) := by
  have ht (i j : Fin 4) :
      Growth 2 n (2^n*c) (fun x => G i j * x i * x j) := by
    simp_rw [mul_assoc]
    exact (((Growth.coord n i).mul (Growth.coord n j)).scale (G i j)).mono (by
      simp only [mul_one,mul_comm |G i j|]
      exact mul_le_mul_of_nonneg_left (h i j) (by positivity)) le_rfl
  refine (Growth.sum Finset.univ _ (fun i => Growth.sum Finset.univ _ (ht i))).mono ?_ le_rfl
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem Growth.diff_form (n : ℕ) (h : matrixCube G c) :
    Growth 2 n (16*(2:ℝ)^n*c) (fun x => matrixForm G x-matrixForm 1 x) := by
  have hh := Growth.form n (G:=G-1) h
  have he : matrixForm (G-1) = fun x => matrixForm G x-matrixForm 1 x := by
    funext x
    simp only [matrixForm,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rwa [he] at hh

theorem Growth.core (n : ℕ) (hQ : matrixCube Q (1/8)) :
    Growth 2 n (16*(2:ℝ)^n*2) (matrixForm Q) := by
  refine Growth.form _ fun i j => ?_
  have hi : |(1 : KineticMatrix) i j| ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> norm_num
  linarith only [abs_sub_abs_le_abs_sub (Q i j) ((1:KineticMatrix) i j),hi,hQ i j]

end Critical.TwoLoop.Return.Difference.Fourth.Wind
