import Critical.AnnulusBallFootprint

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularBallScanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric



open Channel
variable {n : ℕ}





namespace Lattice

variable {K L : ℕ} {A R : ℝ} {m : Fin K → ℕ}

open scoped Classical
variable {K L j : ℕ} {A R : ℝ} {m : Fin K → ℕ} {level : Fin K → ℕ}
    {r : ℝ} {den : Fin K → ℝ} {hd : ∀ i, Real.exp (-(4*A)) ≤ |den i|}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    [StandardBorelSpace Ω] [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {a : Fin (n+1) → Channel}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local instance annularBallScanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularBallScanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option synthInstance.maxHeartbeats 120000

def push (n : ℕ) (c : Fin j → Channel) :
    Directions (n+1) →L[ℝ] Bundle c :=
  ContinuousLinearMap.pi fun i => (c i).lift.comp (coord (n+1) i)

def volumePrice (K L : ℕ) (r : ℝ) := K * ((2*r+1)^4*((2:ℝ)*L)^4)

theorem volumePrice_nn (K L : ℕ) (r : ℝ) : 0 ≤ volumePrice K L r := by
  unfold volumePrice
  positivity

theorem packed_norm (h : Prepared m L A R)
    (v : Raw.Readings a UnitTorus (Tag m L) A) {c : Fin j → Channel}
    (hr : 0 < r) (ha : R+2*L+1 ≤ r/2)
    (hw : ∀ i k, (i:Fin j).val ≤ level k → (c i).ε*(c i).φ.radius ≤ r/2/m k)
    (t : UnitTorus) :
    let d := (h.pairs level den hd).stencil n
    let V := v.motion W d
    ∀ᵐ z ∂ν₀, ∀ b : ℝ, 0 ≤ b → (∀ p ∈ d.active, ‖V.term t p z‖ ≤ b) →
      ‖push n c (V.raw t z)‖ ≤ (volumePrice K L r * ‖push n c‖)*b := by
  let d := (h.pairs level den hd).stencil n
  let V := v.motion W d
  filter_upwards [(ae_ball_iff d.active.countable_toSet).mpr
    (fun p _ => (v.realize W d).identity p.1 t)] with z hz
  intro b hb he
  have hc := volumePrice_nn K L r
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖((push n c (V.raw t z)) i).val‖ ≤ _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  let f := (c i).lift.comp (coord (n+1) i)
  have heq : f (V.raw t z) = ∑ p ∈ d.active, f (V.term t p z) := map_sum _ _ _
  have hx : (f (V.raw t z)).val x =
      ∑ p ∈ hits m L x t r, (f (V.term t p z)).val x := by
    let g : (c i).signal →ₗ[ℝ] ℝ :=
      {toFun := fun u => u.val x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
    change g (f (V.raw t z)) = ∑ p ∈ hits m L x t r, g (f (V.term t p z))
    rw [heq,map_sum]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hx
    obtain ⟨hu,hv⟩ := far h n i (c i) x t ha (hw i) p hp hx
    have hu' : g (f (V.h t p.2)) = 0 := hu
    have hv' : g (f (V.primitive t p.1 z)) = 0 := by
      change g (f ((v.realize W d).U p.1 t z)) = 0
      rw [hz p hp]
      exact hv _
    simp only [Motion.term,map_smul,map_sub,hu',hv',smul_zero,sub_zero]
  change ‖(f (V.raw t z)).val x‖ ≤ _
  rw [hx,mul_assoc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖push n c‖*b)
    (fun p hp => ?_)).trans ?_)
  · refine (ContinuousMap.norm_coe_le_norm _ _).trans ?_
    refine (norm_le_pi_norm ((push n c) (V.term t p z)) i).trans ?_
    exact ((push n c).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (he p (Finset.mem_filter.mp hp).1) (norm_nonneg _))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hit_count h x t hr) (by positivity)

end Lattice
end Critical.Tangent.Cylindrical.Local

