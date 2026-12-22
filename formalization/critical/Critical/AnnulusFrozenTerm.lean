import Critical.AnnulusFrozenGaussian
import Critical.AnnulusFrozenPrimitiveCap
import Critical.AnnulusFrozenAdd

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
local instance annulusFrozenTermInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenTermSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenTermBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {n : ℕ} {Γ I : Type} [MeasurableSpace Γ] {A K : ℝ} {F : Tape → ℝ}

def pairFee (K d : ℝ) := 2*max (2*d) (K*(stop*(2*d)))
def pairLoss (A K d : ℝ) :=
  2*d + K*(stop*(2*d)) + primitiveCap A * (noisePrice * Real.exp (-(K^2/1024)))

private theorem split_price (u : Channel.Directions n) (z : Tape)
    {c x : ℝ} (hc : 0 ≤ c) (hb : c ≤ primitiveCap A)
    (hx : c ≤ x) (hk : 0 ≤ K) :
    ‖scalar u z‖ * c ≤ K * ‖x‖ + primitiveCap A * excess u K z := by
  by_cases h : K < ‖scalar u z‖
  · have hh : excess u K z = ‖scalar u z‖ :=
      indicator_of_mem (show z ∈ {y | K < ‖scalar u y‖} from h) (fun y => ‖scalar u y‖)
    rw [hh,mul_comm (primitiveCap A)]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg hk (norm_nonneg _)))
  have hh : excess u K z = 0 :=
    indicator_of_not_mem (show z ∉ {y | K < ‖scalar u y‖} from h) (fun y => ‖scalar u y‖)
  rw [hh,mul_zero,add_zero]
  exact mul_le_mul (not_lt.mp h) (hx.trans (le_abs_self x)) hc hk

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- A single actual motion term, before multiplication by the weight and
the calibrated denominator. The rare-factor fee is charged only to the
remainder. The input variable is measured before applying the projection. -/
theorem RawMajor.paired (h : RawMajor W ρ 128 F a b r)
    {j : Fin (n+1) → Channel} (v : Raw.Readings j Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) {i : I × I} (hi : i ∈ d.active)
    (t : Γ) (hk : 2 ≤ K)
    (hv : ∀ᵐ z ∂ν₀, ‖v.G i.1 t (Raw.full W j z)‖ ≤ ‖F (project W z)‖) :
    let m := v.motion W (d.stencil n)
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z (pairFee K a) (pairFee K b) (pairLoss A K r) ∧
      ∀ᵐ z ∂ν₀,
        ‖m.localY t i.1 z • m.h t i.2 - m.noise t i.2 z • m.primitive t i.1 z‖ ≤ Z (project W z) := by
  intro m
  have hk' : 0 ≤ K := by linarith
  obtain ⟨Y,U,hY,hU,hu⟩ := RawMajor.motion (p := 64) h (by decide) v d i.1 t hv
  let e := d.stencil n
  let w := e.h i.2 t
  have hw : ‖w‖ = 1 := e.unit t _ hi
  have h₁ := hY.norm.add (by decide) (hU.norm.scale hk')
  have h₂ := (excess_bound W hw hk).scale (primitiveCap A)
  rw [Real.norm_of_nonneg (primitiveCap_nn A)] at h₂
  refine ⟨_,h₁.pad (by decide) (measurable_const.mul (excess_meas w K)) h₂,?_⟩
  have hn : ∀ᵐ z ∂ν₀, m.noise t i.2 z = scalar w (project W z) :=
    Channel.scalarSample_ae W w
  filter_upwards [hu,primitive_cap W v e i.1 t,hn] with z hz ht he
  refine (norm_sub_le _ _).trans ?_
  have hw' : ‖m.h t i.2‖ = 1 := hw
  rw [norm_smul,norm_smul,he,hw',mul_one,hz.1,add_assoc]
  exact add_le_add (le_refl _) (split_price w _ (norm_nonneg _) ht hz.2 hk')

theorem RawMajor.term (h : RawMajor W ρ 128 F a b r)
    {j : Fin (n+1) → Channel} (v : Raw.Readings j Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) {i : I × I} (hi : i ∈ d.active)
    (t : Γ) (hk : 2 ≤ K)
    (hv : ∀ᵐ z ∂ν₀, ‖v.G i.1 t (Raw.full W j z)‖ ≤ ‖F (project W z)‖) :
    let m := v.motion W (d.stencil n)
    let c := ‖-d.weight i.1 i.2 / d.denom i.1‖
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K r) ∧
      ∀ᵐ z ∂ν₀, ‖m.term t i z‖ ≤ Z (project W z) := by
  intro m c
  obtain ⟨Z,hZ,hz⟩ := h.paired v d hi t hk hv
  have hc : 0 ≤ c := norm_nonneg _
  refine ⟨_,hZ.scale hc,?_⟩
  filter_upwards [hz] with z hu
  rw [Motion.term,norm_smul]
  exact mul_le_mul_of_nonneg_left hu hc

end Pieces
end Critical.Tangent.Even
