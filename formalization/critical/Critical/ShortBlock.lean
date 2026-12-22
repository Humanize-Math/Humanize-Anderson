import Critical.ShortWeights

/-!
# Local resolvent blocks inside the test box

The two resolvents are measured in units of the test radius. The cells
are disjoint measurable subsets of the unit torus. We prove the identity
between the sum of their sharp projections and the projection on their
union, and apply the entrywise estimate only inside that union.
-/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

private def restrictL2 (E : Set UnitTorus) (hE : MeasurableSet E)
    (f : UnitTorusL2) : UnitTorusL2 :=
  (MemLp.indicator hE (Lp.memLp f)).toLp _

private theorem restrict_ae (E : Set UnitTorus) (hE : MeasurableSet E) (f : UnitTorusL2) :
    ⇑(restrictL2 E hE f) =ᵐ[(volume : Measure UnitTorus)] E.indicator f :=
  (MemLp.indicator hE (Lp.memLp f)).coeFn_toLp

private def restrictLinear (E : Set UnitTorus) (hE : MeasurableSet E) :
    UnitTorusL2 →ₗ[ℂ] UnitTorusL2 where
  toFun := restrictL2 E hE
  map_add' f g := by
    apply Lp.ext
    filter_upwards [restrict_ae E hE (f+g),restrict_ae E hE f,restrict_ae E hE g,
      Lp.coeFn_add f g,Lp.coeFn_add (restrictL2 E hE f) (restrictL2 E hE g)]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Set.indicator_of_mem hx,h₄,Pi.add_apply]
    · rw [Set.indicator_of_not_mem hx,Set.indicator_of_not_mem hx,Set.indicator_of_not_mem hx,
        add_zero]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [restrict_ae E hE (z • f),restrict_ae E hE f,
      Lp.coeFn_smul z f,Lp.coeFn_smul z (restrictL2 E hE f)] with x h₁ h₂ h₃ h₄
    by_cases hx : x ∈ E <;> simp [h₁,h₂,h₃,h₄,hx]

def cellProject (E : Set UnitTorus) (hE : MeasurableSet E) : UnitTorusOperator :=
  (restrictLinear E hE).mkContinuous 1 fun f => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [restrict_ae E hE f] with x hx
    change ‖restrictL2 E hE f x‖ ≤ ‖f x‖
    by_cases h : x ∈ E <;> simp [hx,h]

theorem cellProject_ae (E : Set UnitTorus) (hE : MeasurableSet E) (f : UnitTorusL2) :
    ⇑(cellProject E hE f) =ᵐ[(volume : Measure UnitTorus)] E.indicator f :=
  restrict_ae E hE f

theorem cellProject_sq (E : Set UnitTorus) (hE : MeasurableSet E) :
    cellProject E hE * cellProject E hE = cellProject E hE := by
  ext f : 1
  rw [ContinuousLinearMap.mul_apply]
  apply Lp.ext
  filter_upwards [cellProject_ae E hE (cellProject E hE f),cellProject_ae E hE f] with x h h'
  by_cases hx : x ∈ E <;> simp [h,h',hx]

theorem cellProject_adjoint (E : Set UnitTorus) (hE : MeasurableSet E) :
    (cellProject E hE).adjoint = cellProject E hE := by
  ext f : 1
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cellProject_ae E hE f,cellProject_ae E hE g] with x hf hg
  by_cases hx : x ∈ E <;> simp [hf,hg,hx]

private theorem sum_ae {n : ℕ} (u : Fin n → UnitTorusL2) (t : Finset (Fin n)) :
    ⇑(∑ i ∈ t, u i) =ᵐ[(volume : Measure UnitTorus)] fun x => ∑ i ∈ t, u i x := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [ih,Lp.coeFn_add (u i) (∑ j ∈ t, u j)] with x hx h
    rw [h,Pi.add_apply,hx]

theorem box_eq_sum {n : ℕ} (cell : Fin n → Set UnitTorus) (hm : ∀ i, MeasurableSet (cell i))
    (hd : Pairwise fun i j => Disjoint (cell i) (cell j)) :
    cellProject (⋃ i, cell i) (MeasurableSet.iUnion hm) =
      ∑ i, cellProject (cell i) (hm i) := by
  ext f : 1
  rw [ContinuousLinearMap.sum_apply]
  apply Lp.ext
  filter_upwards [cellProject_ae _ (MeasurableSet.iUnion hm) f,
    sum_ae (fun i => cellProject (cell i) (hm i) f) Finset.univ,
    ae_all_iff.mpr (fun i => cellProject_ae (cell i) (hm i) f)] with x h₁ h₂ h₃
  rw [h₁,h₂]
  by_cases hx : x ∈ ⋃ i, cell i
  · rw [Set.indicator_of_mem hx]
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [Finset.sum_eq_single i]
    · rw [h₃ i,Set.indicator_of_mem hi]
    · intro j _ hj
      have hh : x ∉ cell j := fun h => Set.disjoint_left.mp (hd hj) h hi
      rw [h₃ j,Set.indicator_of_not_mem hh]
    · simp
  · rw [Set.indicator_of_not_mem hx]
    exact (Finset.sum_eq_zero fun i _ => (h₃ i).trans
      (Set.indicator_of_not_mem (fun hi => hx (Set.mem_iUnion.mpr ⟨i,hi⟩)) _)).symm

private theorem triple (X A Y : UnitTorusOperator) :
    ‖X.adjoint * A * Y‖ ≤ ‖X‖ * ‖A‖ * ‖Y‖ := by
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])

theorem block_tail (T U A : UnitTorusOperator) :
    ‖T.adjoint * A * T‖ ≤ ‖U.adjoint * A * U‖ + (‖T‖+‖U‖)*‖T-U‖*‖A‖ := by
  have he : T.adjoint * A * T = U.adjoint * A * U +
      ((T-U).adjoint * A * T + U.adjoint * A * (T-U)) := by
    simp only [map_sub,sub_mul,mul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
  exact (add_le_add (triple _ _ _) (triple _ _ _)).trans_eq (by ring)

private theorem localize (P Q T A : UnitTorusOperator) (hp : P * P = P) (hq : Q * Q = Q)
    (hs : P.adjoint = P) :
    ‖(P*T).adjoint * A * (Q*T)‖ ≤ ‖P*T‖ * ‖P*A*Q‖ * ‖Q*T‖ := by
  have ha : (P*T).adjoint = T.adjoint * P.adjoint :=
    ContinuousLinearMap.adjoint_comp P T
  have h₁ : (P*T).adjoint * P = (P*T).adjoint := by rw [ha,hs,mul_assoc,hp]
  have h₂ : Q*(Q*T) = Q*T := by rw [← mul_assoc,hq]
  have he : (P*T).adjoint * (P*A*Q) * (Q*T) = (P*T).adjoint * A * (Q*T) := by
    rw [← mul_assoc (P*T).adjoint (P*A) Q,← mul_assoc (P*T).adjoint P A,h₁,
      mul_assoc ((P*T).adjoint*A) Q (Q*T),h₂]
  exact (congrArg norm he.symm).trans_le (triple _ _ _)

theorem finite_blocks {n : ℕ} (cell : Fin n → Set UnitTorus)
    (hm : ∀ i, MeasurableSet (cell i)) (hd : Pairwise fun i j => Disjoint (cell i) (cell j))
    (T A : UnitTorusOperator) {d : ℝ}
    (hl : ∀ i j, ‖cellProject (cell i) (hm i) * A * cellProject (cell j) (hm j)‖ ≤ d) :
    let U := cellProject (⋃ i, cell i) (MeasurableSet.iUnion hm) * T
    ‖U.adjoint * A * U‖ ≤ d * (∑ i, ‖cellProject (cell i) (hm i) * T‖)^2 := by
  intro U
  let P (i) := cellProject (cell i) (hm i)
  let X (i) := P i * T
  have hu : U = ∑ i, X i := by
    dsimp only [U,X,P]
    rw [box_eq_sum cell hm hd,Finset.sum_mul]
  have h (i j) : ‖(X i).adjoint * A * X j‖ ≤ ‖X i‖ * d * ‖X j‖ := by
    refine (localize (P i) (P j) T A (cellProject_sq _ _) (cellProject_sq _ _)
      (cellProject_adjoint _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hl i j) (norm_nonneg _)) (norm_nonneg _)
  have he : U.adjoint * A * U = ∑ i, ∑ j, (X i).adjoint * A * X j := by
    rw [hu,map_sum,Finset.sum_mul,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)).trans_eq ?_)
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  change (∑ i, ‖X i‖) * d * (∑ i, ‖X i‖) = d * (∑ i, ‖X i‖)^2
  ring

/-! ## Summing the changes of radius and the intervening insertions -/

/-- Radii are in units of w, so the first admissible radius is N¹ᐟ⁵⁰.
The multiplicative constant in the geometric estimate allows for a
shortened first or last interval. At each step F C F is the change
of the screening multiplier, while V records the inserted potential.
The two localized heat estimates are the output of the L¹⁶ argument
on the two test cells. -/
structure BlockLevels {n : ℕ} (P : Fin n → UnitTorusOperator)
    (R R' : UnitTorusOperator) (N D : ℝ) where
  m : ℕ
  A : ℕ → Readout.Hamiltonian
  B : ℕ → UnitTorusOperator
  F : ℕ → UnitTorusOperator
  C : ℕ → UnitTorusOperator
  V : ℕ → UnitTorusOperator
  r : ℕ → ℝ
  L : ℝ
  q : ℝ
  nonneg : 0 ≤ L
  ratio : 0 ≤ q
  small : q < 1
  large : 1 ≤ N
  count : (m:ℝ) ≤ L*N
  start : B 0 = R'
  finish : B m = R
  inverse : ∀ l ≤ m, IsDomainInverse (A l) (B l)
  step : ∀ l < m, ∀ u, A (l+1) u = A l u -
    (F l * C l * F l) (u : UnitTorusL2) + V l (u : UnitTorusL2)
  lower : ∀ l < m, N^(1/50:ℝ) ≤ r l
  geometric : ∀ l < m, N^(1/50:ℝ) / r l ≤ L*q^l
  middle : ∀ l < m, ‖C l‖ ≤ L * r l ^ (-2:ℝ)
  left : ∀ l < m, ∀ i, ‖P i * B (l+1) * F l‖ ≤ L * N^(1/2000:ℝ) * r l ^ (1/4:ℝ)
  right : ∀ l < m, ∀ j, ‖F l * B l * P j‖ ≤ L * N^(1/2000:ℝ) * r l ^ (1/4:ℝ)
  insertion : ∀ l < m, ∀ i j, ‖P i * B (l+1) * V l * B l * P j‖ ≤ L*N^(-2:ℝ)
  budget : L^4*(1-q)⁻¹ + L^2 ≤ D

namespace BlockLevels
variable {n : ℕ} {P : Fin n → UnitTorusOperator} {R R' : UnitTorusOperator}
  {N D : ℝ} (s : BlockLevels P R R' N D)

private theorem level_cost {L r z : ℝ} (hn : 1 ≤ N) (hl : 0 ≤ L)
    (hr : N^(1/50:ℝ) ≤ r) (hz : 0 ≤ z) (hg : N^(1/50:ℝ) / r ≤ L*z) :
    L * N^(1/2000:ℝ) * r^(1/4:ℝ) * (L * r^(-2:ℝ)) *
      (L * N^(1/2000:ℝ) * r^(1/4:ℝ)) ≤ L^4*N^(-1/50:ℝ)*z := by
  have hp := zero_lt_one.trans_le hn
  have hm := Real.rpow_pos_of_pos hp (1/50:ℝ)
  have ht := hm.trans_le hr
  have hx : N^(1/1000:ℝ) * r^(-3/2:ℝ) ≤ N^(-1/50:ℝ) * (L*z) := by
    have h₁ := Real.rpow_le_rpow_of_nonpos hm hr (by norm_num : (-1/2:ℝ) ≤ 0)
    have h₂ : r^(-1:ℝ) ≤ (N^(1/50:ℝ))^(-1:ℝ) * (L*z) := by
      rw [Real.rpow_neg_one,Real.rpow_neg_one,← div_eq_inv_mul,le_div_iff₀ hm,
        mul_comm,← div_eq_mul_inv]
      exact hg
    calc
      _ = N^(1/1000:ℝ) * (r^(-1/2:ℝ) * r^(-1:ℝ)) := by
        rw [← Real.rpow_add ht]; norm_num
      _ ≤ N^(1/1000:ℝ) * ((N^(1/50:ℝ))^(-1/2:ℝ) *
          ((N^(1/50:ℝ))^(-1:ℝ) * (L*z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity)
      _ = N^(-29/1000:ℝ) * (L*z) := by
        rw [← mul_assoc ((N^(1/50:ℝ))^(-1/2:ℝ)),← mul_assoc,
          ← Real.rpow_add hm,← Real.rpow_mul hp.le,← Real.rpow_add hp]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (mul_nonneg hl hz)
  calc
    _ = L^3 * ((N^(1/2000:ℝ)*N^(1/2000:ℝ)) *
        (r^(1/4:ℝ)*r^(1/4:ℝ)*r^(-2:ℝ))) := by ring
    _ = L^3 * (N^(1/1000:ℝ) * r^(-3/2:ℝ)) := by
      rw [← Real.rpow_add hp,← Real.rpow_add ht,← Real.rpow_add ht]
      norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_left hx (pow_nonneg hl 3)).trans_eq (by ring)

theorem step_bound (l : ℕ) (hl : l < s.m) (i j : Fin n) :
    ‖P i * (s.B (l+1) - s.B l) * P j‖ ≤
      s.L^4*N^(-1/50:ℝ)*s.q^l + s.L*N^(-2:ℝ) := by
  have he := Readout.inverse_step (H := s.F l * s.C l * s.F l - s.V l)
    (s.inverse (l+1) hl) (s.inverse l hl.le) (by
      intro u
      rw [s.step l hl,ContinuousLinearMap.sub_apply]
      abel)
  let X := P i * s.B (l+1) * s.F l
  let Y := s.F l * s.B l * P j
  have he' : P i * (s.B (l+1) - s.B l) * P j = X*s.C l*Y -
      P i * s.B (l+1) * s.V l * s.B l * P j := by
    rw [he]
    simp only [X,Y,mul_sub,sub_mul,mul_assoc]
  rw [he']
  refine (norm_sub_le _ _).trans (add_le_add ?_ (s.insertion l hl i j))
  have hL := s.nonneg
  have hn := zero_lt_one.trans_le s.large
  have hr := (Real.rpow_pos_of_pos hn (1/50:ℝ)).trans_le (s.lower l hl)
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans (le_trans ?_ (level_cost s.large hL (s.lower l hl)
      (pow_nonneg s.ratio l) (s.geometric l hl))))
  exact mul_le_mul (mul_le_mul (s.left l hl i) (s.middle l hl) (norm_nonneg _) (by positivity))
    (s.right l hl j) (norm_nonneg _) (by positivity)

include s in
theorem bound (i j : Fin n) : ‖P i * (R-R') * P j‖ ≤ D*N^(-1/50:ℝ) := by
  have he : P i * (R-R') * P j =
      ∑ l ∈ Finset.range s.m, P i * (s.B (l+1)-s.B l) * P j := by
    simp only [mul_sub,sub_mul]
    rw [Finset.sum_range_sub (fun l => P i * s.B l * P j),s.finish,s.start]
  have hg : (∑ l ∈ Finset.range s.m, s.q^l) ≤ (1-s.q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one s.ratio s.small]
    exact (summable_geometric_of_lt_one s.ratio s.small).sum_le_tsum _
      (fun l _ => pow_nonneg s.ratio l)
  have hl := s.nonneg
  have hn := zero_lt_one.trans_le s.large
  have hi : (s.m:ℝ) * (s.L * N^(-2:ℝ)) ≤ s.L^2*N^(-1/50:ℝ) := by
    refine (mul_le_mul_of_nonneg_right s.count (by positivity : 0 ≤ s.L * N^(-2:ℝ))).trans ?_
    rw [show s.L*N*(s.L*N^(-2:ℝ)) = s.L^2*(N*N^(-2:ℝ)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [show N*N^(-2:ℝ) = N^(1:ℝ)*N^(-2:ℝ) by rw [Real.rpow_one],← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le s.large (by norm_num)
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun l h =>
    s.step_bound l (Finset.mem_range.mp h) i j)).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ s.L^4*N^(-1/50:ℝ))) hi).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right s.budget (by positivity : 0 ≤ N^(-1/50:ℝ)))
  exact le_of_eq (by ring)

end BlockLevels

/-- In the short-scale units a local difference is bounded by D N⁻¹ᐟ⁵⁰.
The same sum of localized norms of T occurs on the two sides. The
exterior can be charged at the much larger global resolvent norm. -/
structure Block (T R R' : UnitTorusOperator) (N K : ℝ) where
  n : ℕ
  cell : Fin n → Set UnitTorus
  meas : ∀ i, MeasurableSet (cell i)
  disjoint : Pairwise fun i j => Disjoint (cell i) (cell j)
  D : ℝ
  L : ℝ
  E : ℝ
  nonneg : 0 ≤ D
  levels : BlockLevels (fun i => cellProject (cell i) (meas i)) R R' N D
  mass : (∑ i, ‖cellProject (cell i) (meas i) * T‖) ≤ L
  outside :
    let U := cellProject (⋃ i, cell i) (MeasurableSet.iUnion meas) * T
    (‖T‖+‖U‖)*‖T-U‖*‖R-R'‖ ≤ E*N^(-1/50:ℝ)
  budget : D*L^2+E ≤ K

theorem Block.bound {T R R' : UnitTorusOperator} {N K : ℝ}
    (h : Block T R R' N K) (hn : 0 < N) :
    ‖T.adjoint * (R-R') * T‖ ≤ K*N^(-1/50:ℝ) := by
  have hr := Real.rpow_nonneg hn.le (-1/50:ℝ)
  have hd := mul_nonneg h.nonneg hr
  have hu := finite_blocks h.cell h.meas h.disjoint T (R-R') h.levels.bound
  have hm := hu.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) h.mass 2) hd)
  refine (block_tail T _ (R-R')).trans ((add_le_add hm h.outside).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.budget hr)
  exact le_of_eq (by ring)

end Critical.ShortTest.ShortAt
