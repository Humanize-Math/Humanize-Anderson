import Critical.AlarmScaleSmooth
import FixedMass.CumulantIndependentSplit

/-! Local moment bounds for a single velocity insertion, and
perturbative estimates for differences at a fixed heat time. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance scalePointsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {n : ℕ} {V D : Z → UnitTorusOperator} {x H K A : ℝ}

def windowSlot (V : Z → UnitTorusOperator) (x : ℝ) (u : Pair) (z : Z) :=
  physicalHeatSmoothedKernel (peeling x) (V z) u

structure SlotBound (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (n : ℕ)
    (H : ℝ) : Prop where
  positive : 0 ≤ H
  meas : ∀ u, Measurable (windowSlot V x u)
  bound : ∀ u, eLpNorm (windowSlot V x u) n μ ≤ ENNReal.ofReal (H/(Real.exp x)^6)

def Height (x K : ℝ) (C : Ends (Fin n) → ℂ) : Prop :=
  ∀ z, ‖C z‖ ≤ K/(Real.exp x)^(6*n)

theorem SlotBound.production (h : SlotBound μ V x n H)
    (d : SlotBound μ D x n K) (i : Fin n) :
    Height x (cumulantWeightSum (Fin n) * (K * H^(n-1)))
      (physicalHeatCumulant μ (peeling x) (vary V D i)) := by
  intro z
  let f (k : Fin n) := (z (k,false),z (k,true))
  let Y (k) := windowSlot (vary V D i k) x (f k)
  let a (k : Fin n) := if k = i then K else H
  have hh (k) : SlotBound μ (vary V D i k) x n (a k) := by
    unfold vary a
    split
    · exact d
    · exact h
  refine (norm_uvOrderedCumulant_le_of_slotLpBounds (P := μ) Y
    (fun k => (hh k).meas (f k)) (fun k => a k/(Real.exp x)^6)
    (fun k => div_nonneg (hh k).positive (by positivity)) ?_).trans_eq ?_
  · intro k
    rw [Fintype.card_fin]
    exact (hh k).bound (f k)
  have he : (∏ k, a k) = K * H^(n-1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hk : a i = K := if_pos rfl
    rw [hk]
    congr 1
    calc
      _ = ∏ _k ∈ Finset.univ.erase i, H :=
        Finset.prod_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
      _ = _ := by rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ,Fintype.card_fin]
  rw [Finset.prod_div_distrib,he,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,← pow_mul,← mul_div_assoc]

def replaceCost (n : ℕ) (H A : ℝ) :=
  letI : DecidableEq (Fin n) := fun i j => Classical.propDecidable (i = j)
  (Fintype.card (Fin n → Bool) : ℝ) * (cumulantWeightSum (Fin n) * (A * H^(n-1)))

theorem replaceCost_nonneg (n : ℕ) (hH : 0 ≤ H) (hA : 0 ≤ A) : 0 ≤ replaceCost n H A :=
  mul_nonneg (by positivity) (mul_nonneg (cumulantWeightSum_nonneg _) (by positivity))

def Changes (μ : Measure Z) (D V : Z → UnitTorusOperator) (x : ℝ) (n : ℕ) (A : ℝ) :=
  ∀ u, eLpNorm (windowSlot D x u - windowSlot V x u) n μ ≤ ENNReal.ofReal (A/(Real.exp x)^6)

theorem SlotBound.difference (h : SlotBound μ V x n H)
    (hm : ∀ u, Measurable (windowSlot D x u)) (hn : 0 < n)
    (ha : 0 ≤ A) (hh : A ≤ H) (hd : Changes μ D V x n A) :
    Height (n := n) x (replaceCost n H A) (fun z => tensor μ D x z - tensor μ V x z) := by
  intro z
  let f (k : Fin n) := (z (k,false),z (k,true))
  let Y (k) := windowSlot D x (f k)
  let X (k) := windowSlot V x (f k)
  refine (norm_uvOrderedCumulant_sub_le_of_slotLpError (P := μ) Y X (fun k => hm (f k))
    (fun k => h.meas (f k)) (div_nonneg ha (by positivity))
    (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (Real.exp x)^6)) ?_ ?_).trans_eq ?_
  · intro k
    rw [Fintype.card_fin]
    exact h.bound (f k)
  · intro k
    rw [Fintype.card_fin]
    exact hd (f k)
  rw [Fintype.card_fin,div_pow,div_mul_div_comm,← pow_succ',
    Nat.sub_add_cancel hn,← pow_mul,← mul_div_assoc,← mul_div_assoc]
  rfl

end Critical.Shield.Alarm.Mass.Force
