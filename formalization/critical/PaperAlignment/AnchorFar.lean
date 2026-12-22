import PaperAlignment.AnchorSeparated

/-! Locality is needed only for a separated split. A single long kernel
can instead be estimated directly at the required moment order. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchFarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open ProbabilityTheory
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {u B e : ℝ}
local notation "I" => Fin (n+1)
local notation "k" => ((n+1:ℕ):ℝ≥0∞)

def gapPrice (n : ℕ) (B : ℝ) :=
  (1 + (Fintype.card (Fin (n+1) → Bool) : ℝ)) * cumulantWeightSum (Fin (n+1)) * B^n

theorem gapPrice_nonneg (hB : 0 ≤ B) : 0 ≤ gapPrice n B :=
  mul_nonneg (mul_nonneg (by positivity) (cumulantWeightSum_nonneg _)) (pow_nonneg hB _)

def LocalSplit (P : Measure Ω) (X : I → Ω → ℂ) (B e : ℝ) (L : Finset I) : Prop :=
  ∃ Y : I → Ω → ℂ, (∀ i, Measurable (Y i)) ∧ (∀ i (m : ℕ), MemLp (Y i) m P) ∧
    IndepFun (fun ω (i : L) => Y i.1 ω) (fun ω (i : {i // i ∉ L}) => Y i.1 ω) P ∧
    (∀ i, eLpNorm (Y i) k P ≤ ENNReal.ofReal B) ∧
    ∀ i, eLpNorm (X i - Y i) k P ≤ ENNReal.ofReal e

theorem split_bound (z : Relative (n+1)) (X : I → Ω → ℂ) (he : 0 ≤ e) (heb : e ≤ B)
    (hu : 0 < u) (h : gapFactor n * u ≤ uvVertexDiameter (Fin.cons 0 z))
    (hm : ∀ i, AEStronglyMeasurable (X i) P)
    (hb : ∀ i, eLpNorm (X i) k P ≤ ENNReal.ofReal B)
    (hl : ∀ i, u < dist (pairs z i).1 (pairs z i).2 → eLpNorm (X i) k P ≤ ENNReal.ofReal e)
    (hs : ∀ L, Split z u L → LocalSplit P X B e L) :
    ‖uvOrderedCumulant P X‖ ≤ gapPrice n B * e := by
  have hB := he.trans heb
  have hw := cumulantWeightSum_nonneg (Fin (n+1))
  rcases endpoints_split z hu h with ⟨i,hi⟩ | ⟨L,hL⟩
  · let A (j : I) := if j = i then e else B
    have ha (j) : 0 ≤ A j := by unfold A; split <;> assumption
    have h₁ (j : I) : eLpNorm (X j) (Fintype.card I) P ≤ ENNReal.ofReal (A j) := by
      rw [Fintype.card_fin]
      by_cases hj : j = i
      · subst j; simpa only [A,if_true] using hl i hi
      simpa only [A,if_neg hj] using hb j
    refine (mixed_bound X A ha hm h₁).trans ?_
    have hp : ∏ j ∈ Finset.univ.erase i, A j = ∏ _j ∈ Finset.univ.erase i, B :=
      Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hp,Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
      Nat.add_sub_cancel,show A i = e from if_pos rfl,gapPrice]
    rw [add_mul,add_mul,add_mul,one_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  obtain ⟨Y,hY,hM,hI,hYB,hE⟩ := hs L hL
  let Z i := (hm i).mk (X i)
  have hz (i) : X i =ᵐ[P] Z i := (hm i).ae_eq_mk
  rw [uvOrderedCumulant_congr_all_ae X Z hz]
  have hb' (i) : eLpNorm (Y i) (Fintype.card I) P ≤ ENNReal.ofReal B := by
    rw [Fintype.card_fin]; exact hYB _
  have he' (i) : eLpNorm (Z i - Y i) (Fintype.card I) P ≤ ENNReal.ofReal e := by
    have hg : Z i - Y i =ᵐ[P] X i - Y i := (hz i).symm.sub Filter.EventuallyEq.rfl
    rw [Fintype.card_fin,eLpNorm_congr_ae hg]
    exact hE _
  refine (norm_uvOrderedCumulant_le_of_indepFun_approximation Z Y (fun i => (hm i).measurable_mk)
    hY hM L hL.1 hL.2.1 hI he heb hb' he').trans ?_
  rw [Fintype.card_fin,Nat.add_sub_cancel,gapPrice,add_mul,add_mul,add_mul,one_mul]
  exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

end Critical.Tangent.Anchored
end
