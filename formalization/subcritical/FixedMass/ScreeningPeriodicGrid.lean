import FixedMass.PhysicalInverseLocalGaugeSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Periodic square-sine cutoff geometry and a grid at the screening scale. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

private def unitCircleBalanced (x : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) x : ℝ)

private theorem unitCircleBalanced_coe (x : AddCircle (1 : ℝ)) :
    (unitCircleBalanced x : AddCircle (1 : ℝ)) = x :=
  (AddCircle.equivIco _ _).symm_apply_apply x

private theorem unitCircleBalanced_abs_le (x : AddCircle (1 : ℝ)) : |unitCircleBalanced x| ≤ 1 / 2 := by
  have h : unitCircleBalanced x ∈ Ico (-(1 / 2)) (-(1 / 2) + 1) :=
    (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) x).2
  have hUpper : unitCircleBalanced x < -(1 / 2) + 1 := h.2
  exact abs_le.2 ⟨h.1, by linarith only [hUpper]⟩

private theorem unitCircleBalanced_abs_eq_norm (x : AddCircle (1 : ℝ)) : |unitCircleBalanced x| = ‖x‖ := by
  have h := (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero (x := unitCircleBalanced x)).2
    (by simpa only [abs_one] using unitCircleBalanced_abs_le x)
  rwa [unitCircleBalanced_coe, eq_comm] at h

theorem unitCutoffGauge_eq_sin_dist (x y : UnitTorus) (r : ℝ) (j : Fin 4) :
    unitCutoffGauge x r y j = Real.sin (Real.pi * dist (y j) (x j)) ^ 2 / r ^ 2 := by
  let t := unitCircleBalanced (y j - x j)
  have ht : (t : AddCircle (1 : ℝ)) = y j - x j := unitCircleBalanced_coe _
  have hd : |t| = dist (y j) (x j) := by rw [dist_eq_norm]; exact unitCircleBalanced_abs_eq_norm _
  change ((1 - (fourier 1 (y j - x j)).re) / 2) / r ^ 2 = _
  rw [← ht, fourier_coe_apply]
  have hArg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ) =
      (((2 * (Real.pi * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hArg, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul',
    show Real.cos (Real.pi * t) ^ 2 = 1 - Real.sin (Real.pi * t) ^ 2 from
      eq_sub_of_add_eq (Real.cos_sq_add_sin_sq _)]
  have hSin : Real.sin (Real.pi * |t|) ^ 2 = Real.sin (Real.pi * t) ^ 2 := by
    rcases le_or_gt 0 t with ht₀ | ht₀
    · rw [abs_of_nonneg ht₀]
    · rw [abs_of_neg ht₀, mul_neg, Real.sin_neg, neg_sq]
  rw [← hd, hSin]
  ring

theorem closedBall_subset_unitGaugeCube (x : UnitTorus) {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    Metric.closedBall x b ⊆ unitGaugeCube x r (Real.pi ^ 2 * b ^ 2 / r ^ 2) := by
  intro y hy j
  have hDist := (dist_pi_le_iff hb).1 (Metric.mem_closedBall.mp hy) j
  rw [unitCutoffGauge_eq_sin_dist]
  apply div_le_div_of_nonneg_right _ (sq_nonneg r)
  have hS : |Real.sin (Real.pi * dist (y j) (x j))| ≤ Real.pi * b := by
    have hAbs : |Real.sin (Real.pi * dist (y j) (x j))| ≤ Real.pi * dist (y j) (x j) := by
      have h := Real.abs_sin_le_abs (x := Real.pi * dist (y j) (x j))
      simpa only [abs_of_nonneg (mul_nonneg Real.pi_pos.le dist_nonneg)] using h
    exact hAbs.trans (mul_le_mul_of_nonneg_left hDist Real.pi_pos.le)
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hS 2
  simpa only [sq_abs, mul_pow] using hSq

theorem unitGaugeCube_subset_closedBall (x : UnitTorus) {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) :
    unitGaugeCube x r A ⊆ Metric.closedBall x (r * Real.sqrt A / 2) := by
  intro y hy
  apply Metric.mem_closedBall.mpr
  apply (dist_pi_le_iff (by positivity)).2
  intro j
  let d := dist (y j) (x j)
  have hd₀ : 0 ≤ d := dist_nonneg
  have hd : d ≤ 1 / 2 := by
    change dist (y j) (x j) ≤ 1 / 2
    rw [dist_eq_norm]
    simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ) (x := y j - x j) one_ne_zero
  have hArg : Real.pi * d ≤ Real.pi / 2 := by linarith only [mul_le_mul_of_nonneg_left hd Real.pi_pos.le]
  have hLower : 2 * d ≤ Real.sin (Real.pi * d) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hd₀) hArg
    convert h using 1
    field_simp [Real.pi_ne_zero] <;> ring
  have hBound := hy j
  rw [unitCutoffGauge_eq_sin_dist] at hBound
  change Real.sin (Real.pi * d) ^ 2 / r ^ 2 ≤ A at hBound
  have hSin : Real.sin (Real.pi * d) ≤ r * Real.sqrt A := by
    apply (sq_le_sq₀ ((by positivity : 0 ≤ 2 * d).trans hLower) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hA]
    exact ((div_le_iff₀ (sq_pos_of_pos hr)).1 hBound).trans_eq (mul_comm _ _)
  change d ≤ r * Real.sqrt A / 2
  linarith only [hLower,hSin]

def unitScreeningGridCentre (N : ℕ) (u : Fin 4 → Fin N) : UnitTorus :=
  torusProjection4 1 (fun j => (u j).1 / (N : ℝ))

theorem unitScreeningGrid_cover {N : ℕ} (hN : 0 < N) (x : UnitTorus) :
    ∃ j : Fin 4 → Fin N, x ∈ Metric.closedBall (unitScreeningGridCentre N j) (1 / (N : ℝ)) := by
  let v := torusRepresentative4 1 x
  have hR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hZ : 0 < (N : ℤ) := by exact_mod_cast hN
  let a (j : Fin 4) : ℤ := ⌊(N : ℝ) * v j⌋
  let b (j : Fin 4) : ℤ := a j % (N : ℤ)
  have hb₀ : ∀ j, 0 ≤ b j := fun _ => Int.emod_nonneg _ hZ.ne'
  have hbN : ∀ j, b j < (N : ℤ) := fun _ => Int.emod_lt_of_pos _ hZ
  let j₀ (j : Fin 4) : Fin N := ⟨(b j).toNat, by
    exact_mod_cast (show ((b j).toNat : ℤ) < (N : ℤ) by rw [Int.toNat_of_nonneg (hb₀ j)]; exact hbN j)⟩
  refine ⟨j₀,Metric.mem_closedBall.mpr ((dist_pi_le_iff (by positivity)).2 ?_)⟩
  intro j
  have hFloor₀ : (a j : ℝ) ≤ (N : ℝ) * v j := Int.floor_le _
  have hFloor₁ : (N : ℝ) * v j < (a j : ℝ) + 1 := Int.lt_floor_add_one _
  have hI : (b j : ℝ) + (N : ℝ) * ((a j / (N : ℤ) : ℤ) : ℝ) = (a j : ℝ) := by
    exact_mod_cast Int.emod_add_ediv (a j) (N : ℤ)
  have hB : ((j₀ j).1 : ℝ) = (b j : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (hb₀ j))
  have hRep : (((a j : ℝ) / (N : ℝ)) : AddCircle (1 : ℝ)) = unitScreeningGridCentre N j₀ j := by
    change (((a j : ℝ) / (N : ℝ)) : AddCircle (1 : ℝ)) = ((((j₀ j).1 : ℝ) / (N : ℝ)) : AddCircle (1 : ℝ))
    have hEv : (a j : ℝ) / (N : ℝ) = (b j : ℝ) / (N : ℝ) + ((a j / (N : ℤ) : ℤ) : ℝ) := by
      field_simp [hR.ne']
      linarith only [hI]
    have hInt : (((a j / (N : ℤ) : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨a j / (N : ℤ), by simp [zsmul_eq_mul]⟩
    rw [hEv, hB, AddCircle.coe_add, hInt, add_zero]
  have hv : ((v j : ℝ) : AddCircle (1 : ℝ)) = x j := congrFun (torusProjection4_representative 1 x) j
  rw [← hRep, ← hv, dist_eq_norm, ← AddCircle.coe_sub]
  have hNorm : ‖((v j - (a j : ℝ) / (N : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ≤
      ‖v j - (a j : ℝ) / (N : ℝ)‖ := QuotientAddGroup.norm_mk_le_norm
  refine hNorm.trans ?_
  rw [Real.norm_eq_abs]
  have hN₀ : 0 ≤ v j - (a j : ℝ) / (N : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hR]
    simpa only [mul_comm] using hFloor₀
  rw [abs_of_nonneg hN₀, sub_le_iff_le_add, ← add_div, le_div_iff₀ hR]
  simpa only [mul_comm, add_comm] using hFloor₁.le

private def unitCircleGridCentre (N : ℕ) (j : Fin N) : AddCircle (1 : ℝ) :=
  ((j.1 / (N : ℝ) : ℝ) : AddCircle (1 : ℝ))

private theorem unitCircleGrid_near_count {N : ℕ} (hN : 0 < N) (b : ℕ) (x : AddCircle (1 : ℝ)) :
    (Finset.univ.filter (fun j : Fin N => dist (unitCircleGridCentre N j) x ≤ (b : ℝ) / (N : ℝ))).card ≤
      2 * b + 1 := by
  classical
  let d (j : Fin N) := unitCircleBalanced (unitCircleGridCentre N j - x)
  let f (j : Fin N) : ℤ := ⌊(N : ℝ) * d j⌋
  let v : ℝ := unitCircleBalanced x
  have hv : (v : AddCircle (1 : ℝ)) = x := unitCircleBalanced_coe x
  have hR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hZ : 0 < (N : ℤ) := by exact_mod_cast hN
  have hDiff (j : Fin N) : ((d j - ((j.1 : ℝ) / (N : ℝ) - v) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, show (d j : AddCircle (1 : ℝ)) = unitCircleGridCentre N j - x from unitCircleBalanced_coe _,
      AddCircle.coe_sub, hv]
    exact sub_self _
  choose ℓ hℓ using fun j => (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (hDiff j)
  have hDN (j : Fin N) : (N : ℝ) * d j = ((j.1 : ℤ) + (N : ℤ) * ℓ j : ℤ) - (N : ℝ) * v := by
    have hD : ((ℓ j : ℤ) : ℝ) = d j - ((j.1 : ℝ) / (N : ℝ) - v) := by
      simpa only [zsmul_eq_mul, mul_one] using hℓ j
    push_cast
    have hDiv : (N : ℝ) * ((j.1 : ℝ) / (N : ℝ)) = (j.1 : ℝ) := by field_simp [hR.ne']
    linear_combination -(N : ℝ) * hD + hDiv
  have hFrac (j : Fin N) : f j = (j.1 : ℤ) + (N : ℤ) * ℓ j + ⌊-((N : ℝ) * v)⌋ := by
    dsimp only [f]
    rw [hDN, sub_eq_add_neg, Int.floor_intCast_add]
  have hFin : (Finset.Icc (-(b : ℤ)) (b : ℤ)).card = 2 * b + 1 := by
    rw [Int.card_Icc]
    omega
  rw [← hFin]
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    have hd : |d j| ≤ (b : ℝ) / (N : ℝ) := by
      have h := (Finset.mem_filter.mp hj).2
      simpa only [d, unitCircleBalanced_abs_eq_norm, ← dist_eq_norm] using h
    have hBound : |(N : ℝ) * d j| ≤ (b : ℝ) := by
      rw [abs_mul, abs_of_pos hR]
      have h := (le_div_iff₀ hR).1 hd
      simpa only [mul_comm] using h
    have hRange := abs_le.mp hBound
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      exact_mod_cast hRange.1
    · exact (Int.floor_mono (show (N : ℝ) * d j ≤ ((b : ℤ) : ℝ) by exact_mod_cast hRange.2)).trans_eq (Int.floor_intCast _)
  · intro j _ k _ hEq
    have hM : (j.1 : ℤ) + (N : ℤ) * ℓ j = (k.1 : ℤ) + (N : ℤ) * ℓ k := by
      rw [hFrac, hFrac] at hEq
      exact add_right_cancel hEq
    have hMod := congrArg (fun z : ℤ => z % (N : ℤ)) hM
    have hj : (j.1 : ℤ) < (N : ℤ) := by exact_mod_cast j.isLt
    have hk : (k.1 : ℤ) < (N : ℤ) := by exact_mod_cast k.isLt
    have hVal : (j.1 : ℤ) = (k.1 : ℤ) := by
      simpa only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity : 0 ≤ (j.1 : ℤ)) hj,
        Int.emod_eq_of_lt (by positivity : 0 ≤ (k.1 : ℤ)) hk] using hMod
    exact Fin.ext (by exact_mod_cast hVal)

theorem unitScreeningGrid_near_count {N : ℕ} (hN : 0 < N) (b : ℕ) (x : UnitTorus) :
    (Finset.univ.filter (fun j : Fin 4 → Fin N => dist (unitScreeningGridCentre N j) x ≤ (b : ℝ) / (N : ℝ))).card ≤
      (2 * b + 1) ^ 4 := by
  classical
  let T := Finset.univ.filter (fun j : Fin 4 → Fin N => dist (unitScreeningGridCentre N j) x ≤ (b : ℝ) / (N : ℝ))
  let S (i : Fin 4) := Finset.univ.filter (fun j : Fin N => dist (unitCircleGridCentre N j) (x i) ≤ (b : ℝ) / (N : ℝ))
  let f (j : T) (i : Fin 4) : S i := ⟨j.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (dist_pi_le_iff (by positivity)).1 (Finset.mem_filter.mp j.2).2 i⟩⟩
  have hf : Injective f := by
    intro j k hjk
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hjk i)
  have hCard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_pi, Fintype.card_coe] at hCard
  change T.card ≤ (2 * b + 1) ^ 4
  refine hCard.trans ?_
  simp_rw [Fintype.card_coe]
  calc
    _ ≤ ∏ _i : Fin 4, (2 * b + 1) := Finset.prod_le_prod' fun i _ => unitCircleGrid_near_count hN b (x i)
    _ = _ := by simp

theorem exists_balanced_unitTorus_lift (x y : UnitTorus) :
    ∃ a b : Coordinates 4, torusProjection4 1 a = x ∧ torusProjection4 1 b = y ∧ ‖b - a‖ ≤ dist y x := by
  let a := torusRepresentative4 1 x
  let d : Coordinates 4 := fun j => unitCircleBalanced (y j - x j)
  have ha : torusProjection4 1 a = x := torusProjection4_representative 1 x
  have hd : torusProjection4 1 d = y - x := funext fun _ => unitCircleBalanced_coe _
  refine ⟨a,a + d,ha,?_,?_⟩
  · funext j
    change ((a j + d j : ℝ) : AddCircle (1 : ℝ)) = y j
    rw [AddCircle.coe_add, show (a j : AddCircle (1 : ℝ)) = x j from congrFun ha j,
      show (d j : AddCircle (1 : ℝ)) = y j - x j from congrFun hd j]
    abel
  · rw [add_sub_cancel_left]
    apply (pi_norm_le_iff_of_nonneg dist_nonneg).2
    intro j
    rw [Real.norm_eq_abs, show |d j| = dist (y j) (x j) from by rw [dist_eq_norm]; exact unitCircleBalanced_abs_eq_norm _]
    exact (dist_pi_le_iff dist_nonneg).1 le_rfl j

end FixedMass
