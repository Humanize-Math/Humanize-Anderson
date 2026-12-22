import Critical.TensorMatrix

/-! A finite rank-one decomposition for the full anisotropic cube.
Ordered pairs allow the same formula for every entry, including
the diagonal. No symmetry of the array is required. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass Modes
set_option maxHeartbeats 1300000

private def axis (i : Fin 4) (r : ℝ) (j : Fin 4) := if j = i then r else 0

private theorem axis_dot (x : Coordinates 4) (i : Fin 4) (r : ℝ) :
    (∑ j, x j * axis i r j) = x i * r := by
  simp [axis]

private def pairVector (a d : ℝ) (i j : Fin 4) (b : Bool) (n : Fin 4) :=
  if b then axis i (Real.sqrt ((2*a+d)/4)) n + axis j (Real.sqrt ((2*a+d)/4)) n
  else axis i (Real.sqrt ((2*a-d)/4)) n - axis j (Real.sqrt ((2*a-d)/4)) n

private theorem pair_square (a d : ℝ) (ha : 1/16 ≤ a) (hd : |d| ≤ 1/8) (i j : Fin 4) (x : Coordinates 4) :
    (∑ b : Bool, (∑ n, x n * pairVector a d i j b n)^2) =
      d*x i*x j + a*((x i)^2 + (x j)^2) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  have hp : 0 ≤ (2*a+d)/4 := by linarith
  have hm : 0 ≤ (2*a-d)/4 := by linarith
  rw [Fintype.sum_bool]
  simp only [pairVector,if_true,Bool.false_eq_true,if_false,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,axis_dot]
  rw [← add_mul,← sub_mul,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hm]
  ring

theorem ranks_remainder (a : ℝ) (ha : 1/16 ≤ a) (G : KineticMatrix) (hG : matrixCube G (1/8)) :
    ∃ (I : Type) (_h : Fintype I) (v : I → Coordinates 4), ∀ k : Grid 4,
      matrixSymbol G k - (1-8*a)*squareSum (periodicFrequency 1 k) = 1 + ∑ i : I, (∑ j, periodicFrequency 1 k j * v i j)^2 := by
  let d (i j : Fin 4) := G i j - (1:KineticMatrix) i j
  let v (p : Fin 4 × Fin 4 × Bool) : Coordinates 4 :=
    pairVector a (d p.1 p.2.1) p.1 p.2.1 p.2.2
  refine ⟨Fin 4 × Fin 4 × Bool,inferInstance,v,?_⟩
  intro k
  let x := periodicFrequency 1 k
  have he (i j) := pair_square a (d i j) ha (hG i j) i j x
  have hd : (∑ i, ∑ j, d i j*x i*x j) = matrixForm G x - squareSum x := by
    rw [← matrixForm_one]
    simp only [d,matrixForm,sub_mul,Finset.sum_sub_distrib]
  have hs : (∑ i, ∑ j, a*((x i)^2+(x j)^2)) = 8*a*squareSum x := by
    simp only [squareSum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  change 1 + matrixForm G x - (1-8*a)*squareSum x = 1 + ∑ p, (∑ j, x j * v p j)^2
  simp only [Fintype.sum_prod_type,v,he,Finset.sum_add_distrib,hd,hs]
  ring

theorem matrix_ranks (G : KineticMatrix) (hG : matrixCube G (1/8)) :
    ∃ (I : Type) (_h : Fintype I) (v : I → Coordinates 4), ∀ k : Grid 4,
      matrixSymbol G k = 1 + ∑ i : I, (∑ j, periodicFrequency 1 k j * v i j)^2 := by
  obtain ⟨I,hI,v,hv⟩ := ranks_remainder (1/8) (by norm_num) G hG
  refine ⟨I,hI,v,fun k => ?_⟩
  convert hv k using 1
  norm_num

end Critical.Stay.Source
