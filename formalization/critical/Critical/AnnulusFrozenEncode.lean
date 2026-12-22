import Critical.AnnulusFrozenClock
import Critical.AnnulusAtlasField

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenEncodeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical TopologicalSpace

private theorem encoder (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] :
    ∃ ℓ : ℕ → E →L[ℝ] ℝ, MeasurableEmbedding (fun z i => ℓ i z) := by
  choose x h₁ h₂ using fun n => exists_dual_vector'' ℝ (denseSeq E n)
  have hc : Continuous (fun z i => x i z) := continuous_pi fun i => (x i).continuous
  refine ⟨x,hc.measurableEmbedding ?_⟩
  intro u v huv
  by_contra hn
  let w := u-v
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt w (half_pos hw)
  have hx : x i w = 0 := by
    rw [show w = u-v from rfl,map_sub,sub_eq_zero]
    exact congrFun huv i
  have hh := (x i).le_opNorm (w - denseSeq E i)
  rw [map_sub,hx,zero_sub,norm_neg,h₂,Real.norm_eq_abs] at hh
  change |‖denseSeq E i‖| ≤ _ at hh
  rw [abs_of_nonneg (norm_nonneg _)] at hh
  have hu := hh.trans (mul_le_of_le_one_left (norm_nonneg _) (h₁ i))
  rw [dist_eq_norm] at hi
  linarith only [norm_sub_norm_le w (denseSeq E i),hu,hi]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {n : ℕ} {S : (ℕ → Ω) → E} {J : Channel.Directions n →L[ℝ] E}

/-- A single realization works simultaneously for the source and for
the whole arc of Gaussian mixtures of two independent copies. -/
structure Realizer
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (S : (ℕ → Ω) → E) where
  read : Tape → E
  meas : Measurable read
  version : ∀ᵐ z ∂ν₀, read (project W z) = S z
  rotation : ∀ᵐ z ∂ν₀, ∀ᵐ d ∂ν₀, ∀ t,
    read (roll t (project W z,project W d)) = (spinPair (-t) (S z,S d)).1

theorem realize (h : (Channel.joint W n).Test S J) : Nonempty (Realizer W S) := by
  obtain ⟨ℓ,hℓ⟩ := encoder E
  let c (x : E) (i : ℕ) := ℓ i x
  let g := Function.extend c id (fun _ => (0:E))
  have hg : Measurable g := hℓ.measurable_extend measurable_id measurable_const
  have he (x : E) : g (c x) = x := hℓ.injective.extend_apply id (fun _ => (0:E)) x
  let v (i : ℕ) := probe J (ℓ i)
  let F (z : Tape) (i : ℕ) := ∑ j : Fin n, z j (v i j)
  have hm : Measurable F := measurable_pi_lambda _ fun i =>
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hf : ∀ᵐ z ∂ν₀, F (project W z) = c (S z) := by
    filter_upwards [ae_all_iff.mpr (fun i => h.linear (ℓ i))] with z hz
    exact funext hz
  refine ⟨g ∘ F, hg.comp hm,?_,?_⟩
  · filter_upwards [hf] with z hz
    rw [Function.comp_apply,hz,he]
  filter_upwards [hf] with z hz
  filter_upwards [hf] with d hd
  intro t
  have hu : F (roll t (project W z,project W d)) = c (spinPair (-t) (S z,S d)).1 := by
    funext i
    have hu : F (roll t (project W z,project W d)) i =
        Real.cos t * F (project W z) i + Real.sin t * F (project W d) i := by
      simp only [F,roll,Finset.sum_add_distrib,Finset.mul_sum]
    rw [hu,hz,hd]
    simp only [spinPair,c,Real.cos_neg,Real.sin_neg,neg_smul,sub_neg_eq_add,map_add,map_smul,
      smul_eq_mul]
  rw [Function.comp_apply,hu,he]

end Pieces
end Critical.Tangent.Even
