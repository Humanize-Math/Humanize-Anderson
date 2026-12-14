import FixedMass.PhysicalMarkedMixedTreeAttachment

/-! Inserting the residual heat between the diagonal marked mean and
the diagonal covariance gives the differentiated free attachment. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedMixedIsolatedEndpoint (markedFirst attachLeft : Bool) : Fin 4 :=
  if markedFirst then (if attachLeft then 1 else 0) else (if attachLeft then 3 else 2)

def physicalMarkedIsolatedHeatProduct (t : ℝ) (x : Fin 4 → UnitTorus) (i : Fin 4)
    (a b : UnitTorus) : ℝ :=
  compactTorusHeat4 1 t (x i-a) * ∏ j ∈ Finset.univ.erase i, compactTorusHeat4 1 t (x j-b)

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedTreeHeatProduct_eq_isolated (markedFirst attachLeft : Bool) (t : ℝ)
    (z : Fin 3 → UnitTorus) (a b : UnitTorus) :
    let i := physicalMarkedMixedIsolatedEndpoint markedFirst attachLeft
    let x := Fin.cons 0 z
    physicalMarkedMixedTreeHeatProduct markedFirst attachLeft t z a b =
      (if i = 0 then physicalMarkedIsolatedHeatProduct t x i a b
        else physicalMarkedIsolatedHeatProduct t x i b a) := by
  intro i x
  let u := if i=0 then a else b
  let v := if i=0 then b else a
  let p := compactTorusHeat4 1 t
  let c (j : Fin 4) := if j=i then u else v
  have hC₀ : c 0 = a := by
    by_cases h : i=0
    · simp [c,u,v,h]
    · simp [c,u,v,h,Ne.symm h]
  have hC (j : Fin 3) : c j.succ = a+physicalMarkedMixedPlacement markedFirst attachLeft (b-a) j := by
    cases markedFirst <;> cases attachLeft <;> fin_cases j <;>
      simp [c,u,v,i,physicalMarkedMixedIsolatedEndpoint,physicalMarkedMixedPlacement] <;> abel
  have hProd : physicalMarkedIsolatedHeatProduct t x i u v = ∏ j, p (x j-c j) := by
    unfold physicalMarkedIsolatedHeatProduct
    rw [← Finset.mul_prod_erase _ (fun j => p (x j-c j)) (Finset.mem_univ i),show c i = u by simp [c]]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [show c j = v by simp only [c,if_neg (Finset.mem_erase.mp hj).1]]
  have hIso : physicalMarkedMixedTreeHeatProduct markedFirst attachLeft t z a b = ∏ j,p (x j-c j) := by
    rw [Fin.prod_univ_succ,hC₀]
    simp only [x,Fin.cons_zero,Fin.cons_succ,zero_sub,hC]
    have hp : p (-a)=p a := compactTorusHeat4_even 1 t a
    rw [hp]
    unfold physicalMarkedMixedTreeHeatProduct p
    congr 1
    apply Fintype.prod_congr
    intro j
    congr 1
    abel
  rw [hIso,← hProd]
  by_cases h : i=0 <;> simp [u,v,h]

private theorem physicalMarkedResidualHeatPair {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (a b : UnitTorus) :
    (∫ z : UnitTorus × UnitTorus, compactTorusHeat4 1 θ (z.1-z.2)*
      (compactTorusHeat4 1 t (z.1-a)*compactTorusHeat4 1 t (z.2-b)) ∂(volume.prod volume)) =
      compactTorusHeat4 1 (θ+2*t) (a-b) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := compactComplexConnector_pair_smoothing 1 ht (θ := (θ:ℂ)) (by simpa using hθ) 1 a b
  rw [show (θ:ℂ)+2*(t:ℂ) = ((θ+2*t:ℝ):ℂ) by push_cast; ring] at h
  simp only [one_mul,compactTorusComplexHeat4_real_time] at h
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans h
  have h₁ : compactTorusHeat4 1 t (z.1-a) = compactTorusHeat4 1 t (a-z.1) := by
    rw [← neg_sub a z.1,compactTorusHeat4_even]
  have h₂ : compactTorusHeat4 1 t (z.2-b) = compactTorusHeat4 1 t (b-z.2) := by
    rw [← neg_sub b z.2,compactTorusHeat4_even]
  simp only [Complex.ofReal_mul,h₁,h₂]
  ring

set_option maxHeartbeats 2100000 in
theorem physicalMarkedDiagonalProduct_insertion {τ t : ℝ} (ht : 0 < t) (hθ : 0 < τ-2*t)
    (x : Fin 4 → UnitTorus) (i : Fin 4) :
    let p := compactTorusHeat4 1 t
    let K := compactTorusHeat4 1 (τ-2*t)
    (∫ u : UnitTorus × UnitTorus, K (u.1-u.2)*(∫ a,p (x i-a)*p (u.1-a))*
      (∫ b,p (u.2-b)*∏ j ∈ Finset.univ.erase i,p (x j-b)) ∂(volume.prod volume)) =
      ∫ ab : UnitTorus × UnitTorus, compactTorusHeat4 1 τ (ab.2-ab.1)*
        physicalMarkedIsolatedHeatProduct t x i ab.1 ab.2 ∂(volume.prod volume) := by
  intro p K
  let T := UnitTorus × UnitTorus
  letI : OpensMeasurableSpace T := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
  letI : OpensMeasurableSpace (T × T) := inferInstanceAs
    (OpensMeasurableSpace ((UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)))
  let μ : Measure T := (volume : Measure UnitTorus).prod volume
  let F (u ab : T) := (K (u.1-u.2)*(p (u.1-ab.1)*p (u.2-ab.2)))*
    physicalMarkedIsolatedHeatProduct t x i ab.1 ab.2
  have hP : Continuous p := uvCompactTorusHeat4_continuous ht
  have hK : Continuous K := uvCompactTorusHeat4_continuous hθ
  have hH : Continuous (fun ab : T => physicalMarkedIsolatedHeatProduct t x i ab.1 ab.2) :=
    (hP.comp (continuous_const.sub continuous_fst)).mul (continuous_finset_prod _ fun j _ =>
      hP.comp (continuous_const.sub continuous_snd))
  have hF : Continuous (uncurry F) := by
    change Continuous (fun q : T × T => K (q.1.1-q.1.2)*(p (q.1.1-q.2.1)*p (q.1.2-q.2.2))*
      physicalMarkedIsolatedHeatProduct t x i q.2.1 q.2.2)
    exact ((hK.comp ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst))).mul
      ((hP.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))).mul
        (hP.comp ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))))).mul
      (hH.comp continuous_snd)
  have hFI : Integrable (uncurry F) (μ.prod μ) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA (u : T) : (∫ ab,F u ab ∂μ) = K (u.1-u.2)*(∫ a,p (x i-a)*p (u.1-a))*
      (∫ b,p (u.2-b)*∏ j ∈ Finset.univ.erase i,p (x j-b)) := by
    have hC : Continuous (F u) := by
      change Continuous (fun ab : T => (K (u.1-u.2)*(p (u.1-ab.1)*p (u.2-ab.2)))*
        physicalMarkedIsolatedHeatProduct t x i ab.1 ab.2)
      exact (continuous_const.mul
        ((hP.comp (continuous_const.sub continuous_fst)).mul
          (hP.comp (continuous_const.sub continuous_snd)))).mul hH
    have hI : Integrable (F u) μ := hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hI]
    have hFib (a b : UnitTorus) : F u (a,b) =
        (K (u.1-u.2)*(p (x i-a)*p (u.1-a)))*(p (u.2-b)*∏ j ∈ Finset.univ.erase i,p (x j-b)) := by
      dsimp only [F,physicalMarkedIsolatedHeatProduct,p]
      ring
    have hInner (a : UnitTorus) : (∫ b,F u (a,b)) =
        (K (u.1-u.2)*(p (x i-a)*p (u.1-a)))*
          (∫ b,p (u.2-b)*∏ j ∈ Finset.univ.erase i,p (x j-b)) :=
      (integral_congr_ae (.of_forall (hFib a))).trans (integral_const_mul _ _)
    refine (integral_congr_ae (.of_forall hInner)).trans ?_
    rw [integral_mul_const,integral_const_mul]
  have hB (ab : T) : (∫ u,F u ab ∂μ) = compactTorusHeat4 1 τ (ab.2-ab.1)*
      physicalMarkedIsolatedHeatProduct t x i ab.1 ab.2 := by
    dsimp only [F]
    rw [integral_mul_const,physicalMarkedResidualHeatPair ht hθ]
    rw [show τ-2*t+2*t = τ by ring,← neg_sub ab.2 ab.1,compactTorusHeat4_even]
  change (∫ u, _ ∂μ) = ∫ ab, _ ∂μ
  refine (integral_congr_ae (.of_forall fun u => (hA u).symm)).trans ?_
  rw [integral_integral_swap hFI]
  exact integral_congr_ae (.of_forall hB)

set_option maxHeartbeats 2300000 in
theorem physicalMarkedMixedRawDerivative_eq_diagonal_insertion {τ t : ℝ} (ht : 0 < t)
    (hθ : 0 < τ-2*t) (markedFirst attachLeft : Bool) (z : Fin 3 → UnitTorus) :
    let p := compactTorusHeat4 1 t
    let K := compactTorusHeat4 1 (τ-2*t)
    let i := physicalMarkedMixedIsolatedEndpoint markedFirst attachLeft
    let x := Fin.cons 0 z
    compactRelativeMeasureSmoothing4 1 t (physicalMarkedMixedRawDerivative τ markedFirst attachLeft) (fun _ => 1) z =
      ((2*τ)*(∫ u : UnitTorus × UnitTorus, K (u.1-u.2)*(∫ a,p (x i-a)*p (u.1-a))*
        (∫ b,p (u.2-b)*∏ j ∈ Finset.univ.erase i,p (x j-b)) ∂(volume.prod volume)) : ℝ) := by
  intro p K i x
  have hτ : 0 < τ := by linarith only [ht,hθ]
  rw [physicalMarkedMixedRawDerivative_heatProduct hτ ht,physicalMarkedDiagonalProduct_insertion ht hθ x i]
  congr 2
  let k := compactTorusHeat4 1 τ
  let F (ab : UnitTorus × UnitTorus) := k (ab.2-ab.1)*physicalMarkedIsolatedHeatProduct t x i ab.1 ab.2
  have hp : Continuous p := uvCompactTorusHeat4_continuous ht
  have hk : Continuous k := uvCompactTorusHeat4_continuous hτ
  have hF : Continuous F := (hk.comp (continuous_snd.sub continuous_fst)).mul
    ((hp.comp (continuous_const.sub continuous_fst)).mul (continuous_finset_prod _ fun j _ =>
      hp.comp (continuous_const.sub continuous_snd)))
  have hFI : Integrable F ((volume : Measure UnitTorus).prod volume) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ a : UnitTorus, ∫ b : UnitTorus, k (b-a)*physicalMarkedMixedTreeHeatProduct markedFirst attachLeft t z a b) =
    ∫ ab,F ab ∂((volume : Measure UnitTorus).prod volume)
  have hP (a b : UnitTorus) := physicalMarkedMixedTreeHeatProduct_eq_isolated markedFirst attachLeft t z a b
  by_cases h : i=0
  · have hEq (a b : UnitTorus) : physicalMarkedMixedTreeHeatProduct markedFirst attachLeft t z a b =
        physicalMarkedIsolatedHeatProduct t x i a b := by simpa only [i,x,h,if_true] using hP a b
    simp_rw [hEq]
    exact (integral_prod F hFI).symm
  · have hEq (a b : UnitTorus) : physicalMarkedMixedTreeHeatProduct markedFirst attachLeft t z a b =
        physicalMarkedIsolatedHeatProduct t x i b a := by simpa only [i,x,h,if_false] using hP a b
    simp_rw [hEq]
    rw [integral_prod_symm F hFI]
    apply integral_congr_ae
    refine .of_forall fun a => ?_
    apply integral_congr_ae
    refine .of_forall fun b => ?_
    change k (b-a)*physicalMarkedIsolatedHeatProduct t x i b a =
      k (a-b)*physicalMarkedIsolatedHeatProduct t x i b a
    dsimp only [k]
    rw [← neg_sub a b,compactTorusHeat4_even]

end FixedMass
