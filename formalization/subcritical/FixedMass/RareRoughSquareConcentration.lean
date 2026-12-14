import FixedMass.RareMarkedCellConcentration

/-! The squared rough suprema on finitely many local cells admit the
exponential exclusions used for v9 `(poly)`. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def rareRoughSquareExponent (M : ℝ) : ℝ := (2*(M/Real.sqrt (Real.log 2/32))^2)⁻¹

theorem rareRoughSquareExponent_pos {M : ℝ} (hM : 0 < M) : 0 < rareRoughSquareExponent M := by
  have h : 0 < Real.log 2 := Real.log_pos one_lt_two
  dsimp only [rareRoughSquareExponent]
  positivity

theorem rareRoughSquareExponent_log_scale {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    rareRoughSquareExponent (C/Real.sqrt L) = (Real.log 2/(64*C^2))*L := by
  have h : 0 < Real.log 2/32 := div_pos (Real.log_pos one_lt_two) (by norm_num)
  dsimp only [rareRoughSquareExponent]
  rw [div_pow,div_pow,Real.sq_sqrt hL.le,Real.sq_sqrt h.le]
  field_simp [hC.ne',hL.ne',h.ne']
  ring

theorem rareRoughCell_square_exp_bound {Z : Ω → ℝ} (hZ : Measurable Z)
    {a M : ℝ} (ha : 0 ≤ a) (hM : 0 < M)
    (hMom : ∀ p : ℕ, 0 < p → eLpNorm Z p P ≤ ENNReal.ofReal (a+M*Real.sqrt p)) :
    let F (ω : Ω) := Real.exp (rareRoughSquareExponent M*(rareMarkedCellRemainder a (Z ω))^2)
    Integrable F P ∧ (∫ ω,F ω ∂P) ≤ 1+2*Real.exp 1 := by
  intro F
  let θ := M/Real.sqrt (Real.log 2/32)
  have hθ : 0 < θ := by
    have h : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp only [θ]
    positivity
  let Y := rareMarkedCellRemainder a ∘ Z
  have hY : Measurable Y := (continuous_rareMarkedCellRemainder a).measurable.comp hZ
  have h := rare_gaussian_envelope_exp_square hY hθ (by norm_num)
    (rareMarkedCellRemainder_gaussian_scaled_tail hZ ha hM hMom)
  have hF : F = fun ω => Real.exp ((Y ω/θ)^2/2) := by
    funext ω
    change Real.exp ((2*θ^2)⁻¹*(Y ω)^2) = Real.exp ((Y ω/θ)^2/2)
    congr 1
    calc
      _ = (Y ω)^2/(2*θ^2) := by rw [div_eq_mul_inv,mul_comm]
      _ = _ := by
        symm
        rw [div_pow,div_div,mul_comm (θ^2)]
  rw [hF]
  exact h

theorem measureReal_rareRoughCell_square_sum_gt_le {I : Type*} [Fintype I]
    (Z : I → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (hInd : iIndepFun Z P)
    {a M : ℝ} (ha : 0 ≤ a) (hM : 0 < M)
    (hMom : ∀ i (p : ℕ), 0 < p → eLpNorm (Z i) p P ≤ ENNReal.ofReal (a+M*Real.sqrt p)) (b : ℝ) :
    P.real {ω | b < ∑ i, (rareMarkedCellRemainder a (Z i ω))^2} ≤
      (1+2*Real.exp 1)^(Fintype.card I)*Real.exp (-rareRoughSquareExponent M*b) := by
  let X (i : I) (ω : Ω) := (rareMarkedCellRemainder a (Z i ω))^2
  let t := rareRoughSquareExponent M
  have ht : 0 ≤ t := (rareRoughSquareExponent_pos hM).le
  have hX (i : I) : Measurable (X i) :=
    (((continuous_rareMarkedCellRemainder a).measurable.comp (hZ i)).pow_const 2)
  have hXInd : iIndepFun X P := hInd.comp (fun _ z => (rareMarkedCellRemainder a z)^2)
    (fun _ => (continuous_rareMarkedCellRemainder a).measurable.pow_const 2)
  have hEach (i : I) : Integrable (fun ω => Real.exp (t*X i ω)) P ∧
      mgf (X i) P t ≤ 1+2*Real.exp 1 := rareRoughCell_square_exp_bound (hZ i) ha hM (hMom i)
  have hSum : Integrable (fun ω => Real.exp (t*(∑ i, X i) ω)) P :=
    hXInd.integrable_exp_mul_sum hX (fun i _ => (hEach i).1)
  have hB := measure_ge_le_exp_mul_mgf (X := ∑ i, X i) (t := t) b ht hSum
  simp only [Finset.sum_apply] at hB
  have hU : mgf (∑ i, X i) P t ≤ (1+2*Real.exp 1)^(Fintype.card I) := by
    rw [hXInd.mgf_sum hX,← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
      (fun i _ => (hEach i).2)
  have hSub : {ω | b < ∑ i, X i ω} ⊆ {ω | b ≤ ∑ i, X i ω} := by
    intro ω h
    exact mem_setOf.2 (le_of_lt (mem_setOf.1 h))
  refine (measureReal_mono (μ := P) hSub).trans (hB.trans ?_)
  exact (mul_le_mul_of_nonneg_left hU (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

theorem measureReal_rareRough_coloured_square_sum_gt_le {C : Type*} [Fintype C] {I : C → Type*}
    [∀ c, Fintype (I c)] (X Z : ∀ c, I c → Ω → ℝ)
    (hZ : ∀ c i, Measurable (Z c i)) (hInd : ∀ c, iIndepFun (Z c) P)
    {a M e : ℝ} (ha : 0 ≤ a) (hM : 0 < M) (he : 0 ≤ e)
    (hLoc : ∀ c i, ∀ᵐ ω ∂P, |X c i ω-Z c i ω| ≤ e)
    (hMom : ∀ c i (p : ℕ), 0 < p → eLpNorm (Z c i) p P ≤ ENNReal.ofReal (a+M*Real.sqrt p))
    (b : C → ℝ) :
    let N := (∑ c, Fintype.card (I c) : ℕ)
    P.real {ω | 3*((∑ c,b c)+(16*a^2+e^2)*(N : ℝ)) < ∑ c, ∑ i, (X c i ω)^2} ≤
      ∑ c, (1+2*Real.exp 1)^(Fintype.card (I c))*Real.exp (-rareRoughSquareExponent M*b c) := by
  intro N
  let H (c : C) (i : I c) (ω : Ω) := rareMarkedCellRemainder a (Z c i ω)
  have hPoint (c : C) (i : I c) : ∀ᵐ ω ∂P, (X c i ω)^2 ≤ 3*((H c i ω)^2+(16*a^2+e^2)) := by
    filter_upwards [hLoc c i] with ω hω
    let u := rareFormTruncate (4*a) (Z c i ω)
    have hu : |u| ≤ 4*a := (abs_rareFormTruncate _ _ (by positivity)).le.trans (min_le_right _ _)
    have hEq : X c i ω = (X c i ω-Z c i ω)+(H c i ω+u) := by
      dsimp only [H,u,rareMarkedCellRemainder]
      ring
    have hAbs : |X c i ω| ≤ e+|H c i ω|+4*a := by
      rw [hEq]
      exact ((abs_add_le ..).trans (add_le_add hω ((abs_add_le ..).trans (add_le_add le_rfl hu)))).trans_eq (by ring)
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    rw [sq_abs] at hSq
    nlinarith only [hSq,sq_abs (H c i ω),sq_nonneg (e-|H c i ω|),sq_nonneg (e-4*a),sq_nonneg (|H c i ω|-4*a)]
  have hAll : ∀ᵐ ω ∂P, ∀ c i, (X c i ω)^2 ≤ 3*((H c i ω)^2+(16*a^2+e^2)) :=
    ae_all_iff.2 fun c => ae_all_iff.2 (hPoint c)
  have hIncl : ∀ᵐ ω ∂P, ω ∈ {ω | 3*((∑ c,b c)+(16*a^2+e^2)*(N : ℝ)) < ∑ c, ∑ i, (X c i ω)^2} →
      ω ∈ ⋃ c : C, {ω | b c < ∑ i, (H c i ω)^2} := by
    filter_upwards [hAll] with ω hω hBad
    by_contra hn
    have hBound (c : C) : (∑ i, (H c i ω)^2) ≤ b c := le_of_not_gt (fun h => hn (mem_iUnion.2 ⟨c,h⟩))
    have hSum (c : C) : (∑ i, (X c i ω)^2) ≤
        3*(b c+(16*a^2+e^2)*(Fintype.card (I c) : ℝ)) := by
      refine (Finset.sum_le_sum fun i _ => hω c i).trans ?_
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (Fintype.card (I c) : ℝ)]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (hBound c) _) (by norm_num)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hSum c)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Nat.cast_sum] at h
    exact not_lt_of_ge h hBad
  have hB := measure_mono_ae hIncl
  refine (ENNReal.toReal_mono (measure_ne_top _ _) hB).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  exact Finset.sum_le_sum fun c _ => measureReal_rareRoughCell_square_sum_gt_le
    (Z c) (hZ c) (hInd c) ha hM (hMom c) (b c)

end FixedMass
