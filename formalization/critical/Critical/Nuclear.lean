import Critical.ShortTest
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nuclear costs for differences of inverse operators

We take the infimum of uniform finite rank-one costs in operator norm
approximations. Every statement interpreting the infimum as a norm
requires nuclearity. At the infimum, rescaling the finite sums removes
the excess cost while adding an arbitrarily small operator norm error.
-/
noncomputable section
namespace Critical
open PAM4D FixedMass Finset ShortTest
open scoped FixedMass InnerProductSpace InnerProduct
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def Nuclear (J : UnitTorusOperator) : Prop := ∃ D, NuclearTail J D 0

def nuc (J : UnitTorusOperator) : ℝ := sInf {D | NuclearTail J D 0}

variable {J K : UnitTorusOperator} {D E δ η : ℝ}

theorem norm_rank (u v : UnitTorusL2) : ‖rank u v‖ = ‖u‖ * ‖v‖ := by
  rw [rank, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]

private theorem finite_bound {n : ℕ} {u v : ℕ → UnitTorusL2} {a : ℕ → ℝ}
    (h : ∀ i ∈ range n, ‖u i‖ = 1 ∧ ‖v i‖ = 1 ∧ 0 ≤ a i) :
    ‖∑ i ∈ range n, a i • rank (u i) (v i)‖ ≤ ∑ i ∈ range n, a i := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  refine (norm_smul_le (a i) (rank (u i) (v i))).trans_eq ?_
  rw [Real.norm_of_nonneg (h i hi).2.2,norm_rank,(h i hi).1,(h i hi).2.1,
    one_mul,mul_one]

namespace ShortTest.NuclearTail

theorem nonneg (h : NuclearTail J D δ) : 0 ≤ D := by
  obtain ⟨_,_,_,_,ha,hs,_⟩ := h 1 zero_lt_one
  exact (sum_nonneg (fun i hi => (ha i hi).2.2)).trans hs

theorem norm_le (h : NuclearTail J D δ) : ‖J‖ ≤ D + δ := by
  by_contra! hlt
  obtain ⟨_,_,_,_,ha,hs,he⟩ := h ((‖J‖-(D+δ))/2) (by linarith)
  linarith only [(norm_sub_norm_le _ _).trans he, (finite_bound ha).trans hs, hlt]

theorem mono (h : NuclearTail J D δ) (hd : D ≤ E) (he : δ ≤ η) : NuclearTail J E η := by
  intro ε hε
  obtain ⟨n,u,v,a,ha,hs,hb⟩ := h ε hε
  exact ⟨n,u,v,a,ha,hs.trans hd,hb.trans (add_le_add he le_rfl)⟩

theorem zero : NuclearTail 0 0 0 := by
  intro ε hε
  exact ⟨0,0,0,0,by simp,by simp,by simpa using hε.le⟩

theorem negligible (h : ‖J‖ ≤ δ) : NuclearTail J 0 δ := by
  intro ε hε
  exact ⟨0,0,0,0,by simp,by simp,by simpa using h.trans (le_add_of_nonneg_right hε.le)⟩

private def append {α : Type*} (n : ℕ) (u v : ℕ → α) (i : ℕ) : α :=
  if i < n then u i else v (i-n)

private theorem append_sum {α : Type*} [AddCommMonoid α] {m n : ℕ}
    {f g h : ℕ → α} (hl : ∀ i < m, h i = f i) (hr : ∀ i < n, h (m+i) = g i) :
    (∑ i ∈ range (m+n), h i) = (∑ i ∈ range m, f i) + ∑ i ∈ range n, g i := by
  rw [sum_range_add]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => hl i (mem_range.mp hi))
    (sum_congr rfl fun i hi => hr i (mem_range.mp hi))

theorem add (h : NuclearTail J D δ) (k : NuclearTail K E η) :
    NuclearTail (J+K) (D+E) (δ+η) := by
  intro ε hε
  obtain ⟨m,u,v,a,ha,hs,hb⟩ := h (ε/2) (half_pos hε)
  obtain ⟨n,x,y,b,hc,ht,hd⟩ := k (ε/2) (half_pos hε)
  refine ⟨m+n,append m u x,append m v y,append m a b,?_,?_,?_⟩
  · intro i hi
    by_cases h : i < m
    · simpa only [append,if_pos h] using ha i (mem_range.mpr h)
    · have h' := mem_range.mp hi
      simpa only [append,if_neg h] using hc (i-m) (mem_range.mpr (by omega))
  · refine (append_sum (f := a) (g := b) ?_ ?_).trans_le (add_le_add hs ht)
    · intro i hi
      simp [append,hi]
    · intro i _
      simp [append]
  · rw [append_sum (f := fun i => a i • rank (u i) (v i))
      (g := fun i => b i • rank (x i) (y i)) (fun i hi => by simp [append,hi])
      (fun i _ => by simp [append]), add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add hb hd).trans_eq ?_)
    ring

theorem add_exact (h : NuclearTail J D 0) (k : NuclearTail K E 0) :
    NuclearTail (J+K) (D+E) 0 := by simpa only [zero_add] using h.add k

theorem neg (h : NuclearTail J D δ) : NuclearTail (-J) D δ := by
  intro ε hε
  obtain ⟨n,u,v,a,ha,hs,hb⟩ := h ε hε
  refine ⟨n,fun i => -u i,v,a,fun i hi => by simpa using ha i hi,hs,?_⟩
  have hr (i : ℕ) : rank (-u i) (v i) = -rank (u i) (v i) := by
    ext f : 1
    change ⟪v i,f⟫_ℂ • (-u i) = -(⟪v i,f⟫_ℂ • u i)
    rw [smul_neg]
  simp only [hr,smul_neg,sum_neg_distrib,neg_sub_neg,norm_sub_rev]
  simpa only [norm_sub_rev] using hb

theorem sub (h : NuclearTail J D δ) (k : NuclearTail K E η) :
    NuclearTail (J-K) (D+E) (δ+η) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {ι : Type*} (s : Finset ι) (F : ι → UnitTorusOperator) (d : ι → ℝ)
    (h : ∀ i ∈ s, NuclearTail (F i) (d i) 0) :
    NuclearTail (∑ i ∈ s, F i) (∑ i ∈ s, d i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self i s)).add_exact (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem nuc_le (h : NuclearTail J D 0) : nuc J ≤ D :=
  csInf_le (s := {d | NuclearTail J d 0})
    ⟨0,fun _ hd => nonneg hd⟩ h

theorem nuclear (h : NuclearTail J D 0) : Nuclear J := ⟨D,h⟩

/-- Uniform limits of operators with the same nuclear cost budget. -/
theorem of_approx (h : ∀ ε > 0, ∃ T, ‖J-T‖ ≤ ε ∧ NuclearTail T D 0) :
    NuclearTail J D 0 := by
  intro ε hε
  obtain ⟨T,ht,hT⟩ := h (ε/2) (half_pos hε)
  obtain ⟨n,u,v,a,ha,hs,hb⟩ := hT (ε/2) (half_pos hε)
  refine ⟨n,u,v,a,ha,hs,(norm_sub_le_norm_sub_add_norm_sub J T _).trans
    ((add_le_add ht hb).trans_eq ?_)⟩
  ring

end ShortTest.NuclearTail

theorem Nuclear.norm_le (h : Nuclear J) : ‖J‖ ≤ nuc J := by
  apply le_csInf (s := {d | NuclearTail J d 0}) h
  intro d hd
  simpa using NuclearTail.norm_le hd

theorem Nuclear.nonneg (h : Nuclear J) : 0 ≤ nuc J := (norm_nonneg _).trans h.norm_le

/-- Removing an ε excess from the total weight costs at most ε in
operator norm, so the infimum gives an admissible cost itself. -/
theorem Nuclear.tail (h : Nuclear J) : NuclearTail J (nuc J) 0 := by
  intro ε hε
  let d := nuc J + ε/2
  have hd : 0 < d := add_pos_of_nonneg_of_pos h.nonneg (half_pos hε)
  obtain ⟨D,hD,hlt⟩ := exists_lt_of_csInf_lt (s := {a | NuclearTail J a 0}) h
    (show nuc J < d from lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨n,u,v,a,ha,hs,hb⟩ := (show NuclearTail J D 0 from hD) (ε/2) (half_pos hε)
  let r := nuc J / d
  have hr : 0 ≤ r := div_nonneg h.nonneg hd.le
  have hr' : r ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_right (half_pos hε).le)
  have he : r*d = nuc J := div_mul_cancel₀ _ hd.ne'
  refine ⟨n,u,v,fun i => r*a i,fun i hi =>
    ⟨(ha i hi).1,(ha i hi).2.1,mul_nonneg hr (ha i hi).2.2⟩,?_,?_⟩
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hs.trans hlt.le) hr).trans_eq he
  · let T := ∑ i ∈ range n, a i • rank (u i) (v i)
    have ht : ‖T‖ ≤ d := (finite_bound ha).trans (hs.trans hlt.le)
    have hdiff : ‖T - r • T‖ ≤ ε/2 := by
      rw [← one_smul ℝ T, smul_smul, mul_one, ← sub_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hr')]
      refine (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hr')).trans_eq ?_
      rw [sub_mul,one_mul,he]
      unfold d
      ring
    simp only [mul_smul,← smul_sum]
    exact (norm_sub_le_norm_sub_add_norm_sub J T _).trans
      ((add_le_add hb hdiff).trans_eq (by ring))

theorem Nuclear.add (h : Nuclear J) (k : Nuclear K) : Nuclear (J+K) :=
  (h.tail.add_exact k.tail).nuclear

theorem Nuclear.neg (h : Nuclear J) : Nuclear (-J) := h.tail.neg.nuclear

theorem Nuclear.sub (h : Nuclear J) (k : Nuclear K) : Nuclear (J-K) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem nuc_add_le (h : Nuclear J) (k : Nuclear K) : nuc (J+K) ≤ nuc J + nuc K :=
  (h.tail.add_exact k.tail).nuc_le

@[simp] theorem nuc_neg (J : UnitTorusOperator) : nuc (-J) = nuc J := by
  have he : {d | NuclearTail (-J) d 0} = {d | NuclearTail J d 0} := by
    ext d
    exact ⟨fun h => by simpa using NuclearTail.neg h,fun h => NuclearTail.neg h⟩
  rw [nuc,nuc,he]

theorem nuc_sub_le (h : Nuclear J) (k : Nuclear K) : nuc (J-K) ≤ nuc J + nuc K := by
  rw [sub_eq_add_neg]
  simpa using nuc_add_le h k.neg

theorem nuc_sub_comm (J K : UnitTorusOperator) : nuc (J-K) = nuc (K-J) := by
  rw [← nuc_neg (K-J),neg_sub]

theorem nuclear_zero : Nuclear 0 := NuclearTail.zero.nuclear

@[simp] theorem nuc_zero : nuc 0 = 0 := le_antisymm NuclearTail.zero.nuc_le nuclear_zero.nonneg

theorem nuc_triangle {L : UnitTorusOperator} (h : Nuclear (J-K)) (k : Nuclear (K-L)) :
    nuc (J-L) ≤ nuc (J-K) + nuc (K-L) := by
  simpa only [sub_add_sub_cancel] using nuc_add_le h k

private theorem direction (u : UnitTorusL2) :
    ∃ e : UnitTorusL2, ‖e‖ = 1 ∧ u = ‖u‖ • e := by
  by_cases hu : u = 0
  · exact ⟨torusOperatorMode 1 0, (torusOperatorMode_orthonormal 1).norm_eq_one 0, by simp [hu]⟩
  · refine ⟨‖u‖⁻¹ • u,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),one_smul]

theorem rank_tail (u v : UnitTorusL2) : NuclearTail (rank u v) (‖u‖*‖v‖) 0 := by
  obtain ⟨x,hx,he⟩ := direction u
  obtain ⟨y,hy,hf⟩ := direction v
  have hr : rank u v = (‖u‖*‖v‖) • rank x y := by
    ext f : 1
    change ⟪v,f⟫_ℂ • u = (‖u‖*‖v‖) • (⟪y,f⟫_ℂ • x)
    conv_lhs => rw [he,hf]
    rw [inner_smul_left_eq_smul,smul_assoc,smul_comm ⟪y,f⟫_ℂ,smul_smul,mul_comm]
  intro ε hε
  exact ⟨1,fun _ => x,fun _ => y,fun _ => ‖u‖*‖v‖,fun _ _ => ⟨hx,hy,by positivity⟩,
    by simp,by simpa [hr] using hε.le⟩

theorem nuclear_rank (u v : UnitTorusL2) : Nuclear (rank u v) :=
  (rank_tail u v).nuclear

theorem nuc_rank (u v : UnitTorusL2) : nuc (rank u v) = ‖u‖ * ‖v‖ :=
  le_antisymm (rank_tail u v).nuc_le ((norm_rank u v).symm.trans_le (nuclear_rank u v).norm_le)

theorem ShortTest.NuclearTail.smul_nonneg (h : NuclearTail J D 0)
    {a : ℝ} (ha : 0 ≤ a) : NuclearTail (a • J) (a * D) 0 := by
  intro ε hε
  obtain ⟨n,u,v,b,hb,hs,hj⟩ := h (ε/(a+1)) (by positivity)
  refine ⟨n,u,v,fun i => a*b i,fun i hi =>
    ⟨(hb i hi).1,(hb i hi).2.1,mul_nonneg ha (hb i hi).2.2⟩,?_,?_⟩
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hs ha
  · simp only [mul_smul,← smul_sum,← smul_sub,zero_add]
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg ha]
    rw [zero_add] at hj
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) hj (norm_nonneg _)
      (by positivity : 0 ≤ a+1)).trans_eq ?_
    rw [mul_div_cancel₀ _ (by positivity : a+1 ≠ 0)]

private theorem rank_sandwich (A B : UnitTorusOperator) (u v : UnitTorusL2) :
    A * rank u v * B = rank (A u) (B.adjoint v) := by
  ext f : 1
  change A (⟪v, B f⟫_ℂ • u) = ⟪B.adjoint v,f⟫_ℂ • A u
  rw [map_smul,ContinuousLinearMap.adjoint_inner_left]

theorem ShortTest.NuclearTail.sandwich (h : NuclearTail J D 0) (A B : UnitTorusOperator) :
    NuclearTail (A*J*B) (‖A‖*D*‖B‖) 0 := by
  apply NuclearTail.of_approx
  intro ε hε
  let q := ‖A‖*‖B‖
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨n,u,v,a,ha,hs,hj⟩ := h (ε/(q+1)) (by positivity)
  let T := ∑ i ∈ range n, a i • rank (u i) (v i)
  refine ⟨A*T*B,?_,?_⟩
  · rw [← sub_mul,← mul_sub]
    rw [zero_add] at hj
    have ht : ‖A*(J-T)*B‖ ≤ q*‖J-T‖ := by
      refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
        (norm_mul_le A (J-T)) (norm_nonneg B)).trans_eq ?_)
      unfold q
      ring
    refine ht.trans ((mul_le_mul (le_add_of_nonneg_right zero_le_one) hj (norm_nonneg _)
      (by positivity : 0 ≤ q+1)).trans_eq ?_)
    rw [mul_div_cancel₀ _ (by positivity : q+1 ≠ 0)]
  · unfold T
    rw [mul_sum,sum_mul]
    refine (NuclearTail.sum _ _ (fun i => a i * q) ?_).mono ?_ le_rfl
    · intro i hi
      rw [mul_smul_comm,smul_mul_assoc,rank_sandwich]
      refine NuclearTail.smul_nonneg ?_ (ha i hi).2.2
      have hu := A.le_opNorm (u i)
      have hv := B.adjoint.le_opNorm (v i)
      rw [(ha i hi).1,mul_one] at hu
      rw [(ha i hi).2.1,mul_one,LinearIsometryEquiv.norm_map] at hv
      exact (rank_tail _ _).mono (mul_le_mul hu hv (norm_nonneg _) (norm_nonneg _)) le_rfl
    · rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hs hq).trans_eq (by unfold q; ring)

theorem Nuclear.sandwich (h : Nuclear J) (A B : UnitTorusOperator) :
    Nuclear (A*J*B) := (h.tail.sandwich A B).nuclear

theorem nuc_sandwich_le (h : Nuclear J) (A B : UnitTorusOperator) :
    nuc (A*J*B) ≤ ‖A‖*nuc J*‖B‖ := (h.tail.sandwich A B).nuc_le

theorem finite_rank_tail (V : Submodule ℂ UnitTorusL2) [FiniteDimensional ℂ V]
    (h : ∀ x, J x ∈ V) :
    NuclearTail J ((Module.finrank ℂ V:ℝ)*‖J‖) 0 := by
  let b := stdOrthonormalBasis ℂ V
  let u := fun i => (b i : UnitTorusL2)
  have he : J = ∑ i, rank (u i) (J.adjoint (u i)) := by
    ext x : 1
    rw [ContinuousLinearMap.sum_apply]
    have hh := congrArg V.subtype (b.sum_repr' ⟨J x,h x⟩)
    rw [map_sum] at hh
    refine hh.symm.trans (sum_congr rfl fun i _ => ?_)
    change ⟪u i, J x⟫_ℂ • u i = ⟪J.adjoint (u i), x⟫_ℂ • u i
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hs : NuclearTail (∑ i, rank (u i) (J.adjoint (u i)))
      (∑ _i : Fin (Module.finrank ℂ V), ‖J‖) 0 := by
    refine NuclearTail.sum _ _ _ (fun i _ => ?_)
    have hu : ‖u i‖ = 1 := b.orthonormal.norm_eq_one i
    refine (rank_tail _ _).mono ?_ le_rfl
    have hl := J.adjoint.le_opNorm (u i)
    rw [hu,mul_one,LinearIsometryEquiv.norm_map] at hl
    rwa [hu,one_mul]
  rw [← he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact hs

/-- Approximate only the insertion. Its finite rank part may be estimated
by the norm of the full operator plus the nuclear cost of the remainder. -/
theorem approximate_rank_tail (V : Submodule ℂ UnitTorusL2) [FiniteDimensional ℂ V]
    (hK : ∀ x, K x ∈ V) (h : NuclearTail (J-K) D 0) :
    NuclearTail J ((Module.finrank ℂ V:ℝ)*‖J‖ + ((Module.finrank ℂ V:ℝ)+1)*D) 0 := by
  have hn : ‖K‖ ≤ ‖J‖ + D := by
    have hn' := norm_sub_norm_le K J
    rw [norm_sub_rev] at hn'
    linarith only [hn',h.norm_le]
  have hs := h.add_exact (finite_rank_tail V hK)
  rw [sub_add_cancel] at hs
  exact hs.mono (by
    linarith only [mul_le_mul_of_nonneg_left hn
      (Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ V))]) le_rfl

/-- In the resolvent identity the leading operator norm is that of the
whole difference A J B. Only the approximation error pays for both
resolvent norms. -/
theorem approximate_sandwich_tail (V : Submodule ℂ UnitTorusL2) [FiniteDimensional ℂ V]
    (hK : ∀ x, K x ∈ V) (h : NuclearTail (J-K) D 0) (A B : UnitTorusOperator) :
    NuclearTail (A*J*B) ((Module.finrank ℂ V:ℝ)*‖A*J*B‖ +
      ((Module.finrank ℂ V:ℝ)+1)*(‖A‖*D*‖B‖)) 0 := by
  let U := V.map A.toLinearMap
  have hu : ∀ x, (A*K*B) x ∈ U :=
    fun x => ⟨K (B x),hK (B x),rfl⟩
  have he := h.sandwich A B
  rw [mul_sub,sub_mul] at he
  have hd : (Module.finrank ℂ U:ℝ) ≤ (Module.finrank ℂ V:ℝ) :=
    Nat.cast_le.mpr (Submodule.finrank_map_le A.toLinearMap V)
  refine (approximate_rank_tail U hu he).mono ?_ le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (add_le_add hd le_rfl) he.nonneg)

theorem nuc_sandwich_rank_le (V : Submodule ℂ UnitTorusL2) [FiniteDimensional ℂ V]
    (hK : ∀ x, K x ∈ V) (h : Nuclear (J-K)) (A B : UnitTorusOperator) :
    nuc (A*J*B) ≤ (Module.finrank ℂ V:ℝ)*‖A*J*B‖ +
      ((Module.finrank ℂ V:ℝ)+1)*(‖A‖*nuc (J-K)*‖B‖) :=
  (approximate_sandwich_tail V hK h.tail A B).nuc_le

end Critical
