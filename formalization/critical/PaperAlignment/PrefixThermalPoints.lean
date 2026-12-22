import PaperAlignment.PrefixThermalTensor
import Critical.AlarmScalePoints

/-! Pointwise moment bounds and slot replacement for kernels at the selected heat time. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthPointProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {n : ℕ} {V D : Z → UnitTorusOperator} {x H K A : ℝ}

def windowSlot_σ (V : Z → UnitTorusOperator) (x : ℝ) (u : Pair) (z : Z) :=
  physicalHeatSmoothedKernel (short_time x) (V z) u

structure SlotBound_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (n : ℕ)
    (H : ℝ) : Prop where
  positive : 0 ≤ H
  meas : ∀ u, Measurable (windowSlot_σ V x u)
  bound : ∀ u, eLpNorm (windowSlot_σ V x u) n μ ≤ ENNReal.ofReal (H/(Real.exp x)^6)

theorem SlotBound_σ.production (h : SlotBound_σ μ V x n H)
    (d : SlotBound_σ μ D x n K) (i : Fin n) :
    Height x (cumulantWeightSum (Fin n) * (K * H^(n-1)))
      (physicalHeatCumulant μ (short_time x) (vary V D i)) := by
  intro z
  let f (k : Fin n) := (z (k,false),z (k,true))
  let Y (k) := windowSlot_σ (vary V D i k) x (f k)
  let a (k : Fin n) := if k = i then K else H
  have hh (k) : SlotBound_σ μ (vary V D i k) x n (a k) := by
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

def Changes_σ (μ : Measure Z) (D V : Z → UnitTorusOperator) (x : ℝ) (n : ℕ) (A : ℝ) :=
  ∀ u, eLpNorm (windowSlot_σ D x u - windowSlot_σ V x u) n μ ≤ ENNReal.ofReal (A/(Real.exp x)^6)

theorem SlotBound_σ.difference (h : SlotBound_σ μ V x n H)
    (hm : ∀ u, Measurable (windowSlot_σ D x u)) (hn : 0 < n)
    (ha : 0 ≤ A) (hh : A ≤ H) (hd : Changes_σ μ D V x n A) :
    Height (n := n) x (replaceCost n H A) (fun z => tensor_σ μ D x z - tensor_σ μ V x z) := by
  intro z
  let f (k : Fin n) := (z (k,false),z (k,true))
  let Y (k) := windowSlot_σ D x (f k)
  let X (k) := windowSlot_σ V x (f k)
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
