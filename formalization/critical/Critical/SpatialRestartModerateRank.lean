import Critical.StayMaximum
import Critical.ContactEighthState
noncomputable section
namespace Critical.Stay.Source.Moderate
open PAM4D FixedMass MeasureTheory Modes ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance moderateRankFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moderateRankSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 120000

open Filter Topology
local notation "V" => (volume : Measure UnitTorus)

def weighted (ω : UnitTorus → ℝ) : Set (ℝ × UnitTorusL2) :=
  {p | ∀ᵐ y ∂V, ‖p.2 y‖ ≤ p.1*Real.exp (ω y)}

theorem weighted_closed (ω : UnitTorus → ℝ) : IsClosed (weighted ω) := by
  apply IsSeqClosed.isClosed
  intro u f hu hf
  have hf₂ : Tendsto (fun j => (u j).2) atTop (𝓝 f.2) := (continuous_snd.tendsto f).comp hf
  obtain ⟨n,hs,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hf₂).exists_seq_tendsto_ae
  have h : ∀ᵐ y ∂V, ∀ i, ‖(u (n i)).2 y‖ ≤ (u (n i)).1*Real.exp (ω y) :=
    ae_all_iff.mpr fun i => hu (n i)
  filter_upwards [h,hn] with y hy hlim
  exact le_of_tendsto_of_tendsto hlim.norm
    (((((continuous_fst.tendsto f).comp hf)).comp hs.tendsto_atTop).mul_const _) (.of_forall hy)

theorem weighted_convex (ω : UnitTorus → ℝ) : Convex ℝ (weighted ω) := by
  intro f hf g hg r s hr hs _
  filter_upwards [hf,hg,Lp.coeFn_smul r f.2,Lp.coeFn_smul s g.2,
    Lp.coeFn_add (r • f.2) (s • g.2)] with y hy hy' he he' h
  change ‖(r • f.2 + s • g.2) y‖ ≤ (r*f.1+s*g.1)*Real.exp (ω y)
  rw [h,Pi.add_apply,he,he',Pi.smul_apply,Pi.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hy hr) (mul_le_mul_of_nonneg_left hy' hs)).trans_eq ?_
  ring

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

theorem ranks_remainder (G : KineticMatrix) (hG : matrixCube G (1/8)) :
    ∃ v : (Fin 4 × Fin 4 × Bool) → Coordinates 4, (∀ i, ‖v i‖ ≤ 2) ∧ ∀ k : Grid 4,
      matrixSymbol G k - (1-8*(1/16))*squareSum (periodicFrequency 1 k) = 1 + ∑ i, (∑ j, periodicFrequency 1 k j * v i j)^2 := by
  let a : ℝ := 1/16
  have ha : 1/16 ≤ a := le_rfl
  let d (i j : Fin 4) := G i j - (1:KineticMatrix) i j
  let v (p : Fin 4 × Fin 4 × Bool) : Coordinates 4 :=
    pairVector a (d p.1 p.2.1) p.1 p.2.1 p.2.2
  refine ⟨v,?_,?_⟩
  · intro p
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr ?_
    intro n
    have hs (r : ℝ) (hr : r ≤ 1) (j : Fin 4) : ‖axis j (Real.sqrt r) n‖ ≤ 1 := by
      unfold axis
      split
      · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hr⟩
      · simp
    have hd : |d p.1 p.2.1| ≤ 1/8 := hG _ _
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    unfold v pairVector
    split
    · exact (norm_add_le _ _).trans ((add_le_add (hs _ (by unfold a;linarith) _) (hs _ (by unfold a;linarith) _)).trans (by norm_num))
    · exact (norm_sub_le _ _).trans ((add_le_add (hs _ (by unfold a;linarith) _) (hs _ (by unfold a;linarith) _)).trans (by norm_num))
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

end Critical.Stay.Source.Moderate
