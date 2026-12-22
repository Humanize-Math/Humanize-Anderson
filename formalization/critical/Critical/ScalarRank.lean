import Critical.SiteAverage

/-! Scale a rank certificate before summing the errors. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

theorem scalar_nuc {u : ℝ} (hu : 0 ≤ u) (J : UnitTorusOperator) :
    nuc (u • J) = u*nuc J := by
  rcases hu.eq_or_lt with h|h
  · rw [← h,zero_smul,zero_mul]
    exact le_antisymm ShortTest.NuclearTail.zero.nuc_le nuclear_zero.nonneg
  have hh : u⁻¹ • (u • J) = J := inv_smul_smul₀ h.ne' _
  by_cases hn : Nuclear J
  · have hm := hn.tail.smul_nonneg hu
    have hc := (hm.nuclear.tail.smul_nonneg (inv_nonneg.mpr hu)).nuc_le
    rw [hh,← div_eq_inv_mul,le_div_iff₀' h] at hc
    exact le_antisymm hm.nuc_le hc
  have he (K : UnitTorusOperator) (hk : ¬ Nuclear K) : nuc K = 0 := by
    have hz : {D | ShortTest.NuclearTail K D 0} = ∅ :=
      Set.eq_empty_of_subset_empty (fun D hd => False.elim (hk ⟨D,hd⟩))
    rw [nuc,hz,Real.sInf_empty]
  rw [he J hn,mul_zero]
  apply he
  intro hc
  have hm := (hc.tail.smul_nonneg (inv_nonneg.mpr hu)).nuclear
  rw [hh] at hm
  exact hn hm

theorem RankCost.scale {J r c ε u : ℝ} (p : RankCost J r c ε) (hu : 0 ≤ u) :
    Nonempty (RankCost (u*J) r (u*c) (u*ε)) := by
  letI := p.finite
  refine ⟨{ A := u • p.A
            B := p.B
            V := p.V
            K := p.K
            S := p.S
            range := p.range
            error := p.error
            rank := p.rank
            cost := ?_
            op := ?_
            remainder := ?_ }⟩
  · rw [smul_mul_assoc,smul_mul_assoc,scalar_nuc hu]
    exact congrArg (u * ·) p.cost
  · rw [smul_mul_assoc,smul_mul_assoc]
    refine (norm_smul_le u (p.A*p.V*p.B)).trans ?_
    rw [Real.norm_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left p.op hu
  · have hh := norm_smul_le u p.A
    rw [Real.norm_of_nonneg hu] at hh
    have hr : 0 ≤ r := (Nat.cast_nonneg _).trans p.rank
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p.remainder hu)
    rw [mul_left_comm u,← mul_assoc u,← mul_assoc u]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh p.error.nonneg) (norm_nonneg _)) (by positivity)

theorem Anchor.scale {J : ℝ → ℝ} {a h G u v : ℝ} (p : Anchor J a h G)
    (hu : 0 ≤ u) (hv : u ≤ v) (hg : 0 ≤ G) :
    Nonempty (Anchor (fun t => u*J t) a h (v*G)) := by
  refine ⟨⟨p.r,fun t => u*p.c t,u*p.ε,p.small.const_mul u,
    p.rank.mono (fun _ hx => hx.some.scale hu),?_⟩⟩
  rw [integral_const_mul]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left p.localAverage hu).trans
    (mul_le_mul_of_nonneg_right hv hg))
  exact le_of_eq (by ring)

end Critical
