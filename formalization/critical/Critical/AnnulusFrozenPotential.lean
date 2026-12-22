import Critical.AnnulusFrozenEncode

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
local instance annulusFrozenPotentialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Critical.Sampling
open Turn

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ}
    {J : Lp ℝ 2 ξ →L[ℝ] E} {g : E → ℝ}

theorem fresh_price {τ : Measure E} [IsProbabilityMeasure τ]
    (d : FreshNoise ξ τ J) (hg : Measurable g) (x : E) :
    ‖d.potential g x‖^2 ≤ stop *
      ∫ p, ‖g (spinPair (-p.2) (x,p.1)).1‖^2 ∂τ.prod arc := by
  let t := swirlTurn coin τ d.rotate
  let G (p : E × ℝ) := ‖g (spinPair (-p.2) (x,p.1)).1‖^2
  have hm : Measurable G :=
    (hg.comp ((spinPair_cont.measurable.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd.neg)).fst)).norm.pow_const _
  have hh : MeasurePreserving Prod.fst (τ.prod coin) τ :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hu := hh.prod (MeasurePreserving.id arc)
  have he : (∫ p, t.pull (fun z => g z.2) (0,x) p ^ 2 ∂(τ.prod coin).prod arc) =
      ∫ p, G p ∂τ.prod arc := by
    rw [← hu.map_eq,integral_map hu.measurable.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with p
    simp only [G,Real.norm_eq_abs,sq_abs]
    rfl
  change _ ≤ stop * ∫ p, G p ∂τ.prod arc
  rw [← he]
  by_cases h : MemLp (t.pull (fun z => g z.2) (0,x)) 2 ((τ.prod coin).prod arc)
  · exact (t.point (stamp d.W) h).trans (mul_le_mul_of_nonneg_right (stamp_norm d.W)
      (integral_nonneg fun _ => sq_nonneg _))
  change ‖t.primitive (stamp d.W) (fun z => g z.2) (0,x)‖^2 ≤ _
  rw [Turn.primitive,Turn.vector,dif_neg h,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact mul_nonneg stop_nonneg (integral_nonneg fun _ => sq_nonneg _)

theorem fresh_orbit {S : (ℕ → Ω) → E} (h : Realizer W S) (hg : Measurable g)
    (hs : Measurable S) [IsProbabilityMeasure ((ν₀).map S)]
    (d : FreshNoise ξ ((ν₀).map S) J) :
    ∀ᵐ z ∂ν₀, ‖d.potential g (S z)‖ ≤ stop * (orbit W).smooth (g ∘ h.read) (project W z) := by
  have hT := (project_law W).prod (MeasurePreserving.id arc)
  have hS := (show MeasurePreserving S ν₀ ((ν₀).map S) from ⟨hs,rfl⟩).prod (MeasurePreserving.id arc)
  filter_upwards [h.rotation] with z hz
  let F (p : Tape × ℝ) := ‖g (h.read (roll p.2 (project W z,p.1)))‖^2
  let G (p : E × ℝ) := ‖g (spinPair (-p.2) (S z,p.1)).1‖^2
  have hf : Measurable F :=
    ((hg.comp h.meas).comp (roll_measurable.comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))).norm.pow_const _
  have hm : Measurable G :=
    (hg.comp ((spinPair_cont.measurable.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd.neg)).fst)).norm.pow_const _
  have he : (∫ p, G p ∂((ν₀).map S).prod arc) = ∫ p, F p ∂(tapeLaw W).prod arc := by
    rw [← hT.map_eq,← hS.map_eq,integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable,
      integral_map hS.measurable.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with p hp
    exact congrArg (fun x => ‖g x‖^2) (hp p.2).symm
  have hu : ‖d.potential g (S z)‖^2 ≤ stop * ∫ p, G p ∂((ν₀).map S).prod arc :=
    fresh_price d hg _
  rw [he,arc_price] at hu
  have ht : 0 ≤ ∫ p, F p ∂(tapeLaw W).prod clock := integral_nonneg fun _ => sq_nonneg _
  change _ ≤ stop * Real.sqrt (∫ p, F p ∂(tapeLaw W).prod clock)
  apply le_of_sq_le_sq _ (mul_nonneg stop_nonneg (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt ht,sq stop,mul_assoc]
  exact hu

end Pieces
end Critical.Tangent.Even
