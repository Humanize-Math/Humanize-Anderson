import Critical.AnnulusFrozenSite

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
local instance annulusFrozenPlaceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenPlaceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenPlaceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
    {n : ℕ} {Γ I : Type} [MeasurableSpace Γ] {A K δ ε : ℝ} {F : Tape → ℝ}



theorem recurrent_cell (j : Fin (n+1) → Channel) (v : Raw.Scan Ω Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (i : I) (t : Γ)
    (ha : Allowance W ρ 128 (v.G i t) a b r δ) :
    Cell W (v.readings W j) d i t ρ a b (r+δ) := by
  have hm : Measurable (v.G i t) := (v.measured i).comp (measurable_const.prodMk measurable_id)
  obtain ⟨F,hF,h⟩ := ha.visible j (Raw.Scan.rebuild W j) hm (v.bound i t)
  have he : Measurable ((v.readings W j).G i t) :=
    ((v.readings W j).measured i).comp measurable_prodMk_left
  exact RawMajor.row (p:=64) hF (by decide) (j:=j) (Cylindrical.Local.tube_open n
    (d.level i) (d.center i t) (d.width i)) he h

variable {j : Fin (n+1) → Channel} {v : Raw.Readings j Γ I A}
    {d : Cylindrical.Local.GridPairs Γ I A} {t : Γ}

theorem Cell.primitive {i : I} (h : Cell W v d i t ρ a b r) :
    let m := v.motion W (d.stencil n)
    ∃ Y U : Tape → ℝ, RawMajor W ρ 128 Y (2*a) (2*b) (2*r) ∧
      RawMajor W ρ 128 U (stop*(2*a)) (stop*(2*b)) (stop*(2*r)) ∧
      ∀ᵐ z ∂ν₀, m.localY t i z = Y (project W z) ∧ ‖m.primitive t i z‖ ≤ U (project W z) := by
  intro m
  obtain ⟨Y,hY,he⟩ := h
  let e := d.stencil n
  let L := Raw.localField W j (e.region i t)
  have he' : ∀ᵐ z ∂ν₀, Y (project W z) = v.F W e i t (L z) := he
  have hf : Measurable (v.F W e i t) := (v.measured_F W e i).comp measurable_prodMk_left
  obtain ⟨U,hU,hg⟩ := RawMajor.ou_major (p:=64) hY (by decide) j (e.region i t) hf
    (he'.mono fun _ hz => (congrArg norm hz.symm).le)
  refine ⟨Y,U,hY,hU,?_⟩
  filter_upwards [he',hg,(v.realize W e).local_test i t,
    (v.realize W e).identity i t] with z hz hu ha hb
  exact ⟨ha.trans hz.symm,(congrArg norm hb).le.trans hu⟩

private theorem split_excess (u : Channel.Directions n) (z : Tape)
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


theorem Cell.paired {i : I × I} (h : Cell W v d i.1 t ρ a b r)
    (hi : i ∈ d.active) (hk : 2 ≤ K) :
    let m := v.motion W (d.stencil n)
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z (pairFee K a) (pairFee K b) (pairLoss A K r) ∧
      ∀ᵐ z ∂ν₀,
        ‖m.localY t i.1 z • m.h t i.2 - m.noise t i.2 z • m.primitive t i.1 z‖ ≤ Z (project W z) := by
  intro m
  have hk' : 0 ≤ K := by linarith
  obtain ⟨Y,U,hY,hU,hu⟩ := h.primitive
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
  exact add_le_add (le_refl _) (split_excess w _ (norm_nonneg _) ht hz.2 hk')


theorem Cell.term {i : I × I} (h : Cell W v d i.1 t ρ a b r)
    (hi : i ∈ d.active) (hk : 2 ≤ K) :
    let m := v.motion W (d.stencil n)
    let c := ‖-d.weight i.1 i.2 / d.denom i.1‖
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K r) ∧
      ∀ᵐ z ∂ν₀, ‖m.term t i z‖ ≤ Z (project W z) := by
  intro m c
  obtain ⟨Z,hZ,hz⟩ := h.paired hi hk
  have hc : 0 ≤ c := norm_nonneg _
  refine ⟨_,hZ.scale hc,?_⟩
  filter_upwards [hz] with z hu
  rw [Motion.term,norm_smul]
  exact mul_le_mul_of_nonneg_left hu hc



end Pieces
end Critical.Tangent.Even
