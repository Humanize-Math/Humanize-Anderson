import Critical.AnnulusPowerEvents

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moderatePriceFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moderatePriceFullProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}
open Reset Method.MeanPath Deep

def Concentrated16 (Z : Depth) (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∃ γ₁ : ℝ, 0 < γ₁ ∧
  ∀ o : Optic (Space Ω) β, o.γ ≤ γ₁ →
    ∃ D : ℝ, 0 < D ∧ ∀ ξ : ℝ, ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (supply P).real E ≤ Real.exp (-9*(Z.val*M)) ∧ ∀ z ∉ E,
      ∀ n : ℕ, (∀ l ≤ n, a.τ ≤ stage t l) →
        Prices16 o t n ⌈100*Real.log M⌉₊
          (pairedPayment o a W₀ j t (gate16 M D σ) (gate16 M D 10) ξ z)
          (priceFactor o q ξ*gate16 M D σ) (M^(-8-σ/2))

theorem ModerateFlags.concentrated16 (h : ModerateFlags W₀ φ m L B J K) (Z : Depth) :
    Concentrated16 Z W₀ φ m L B J K := by
  obtain ⟨γ,hγ,hh⟩ := h
  refine ⟨γ,hγ,?_⟩
  intro o ho
  obtain ⟨D,hD,hv⟩ := hh o ho
  refine ⟨D,hD,?_⟩
  intro ξ σ hσ hl
  filter_upwards [hv hσ (by linarith),hv (by norm_num : (0:ℝ) < 10) le_rfl,
    any_layer16 W₀ φ m o hσ hl hD Z.val ξ, eventually_ge_atTop (512:ℝ)] with M hv hw hb hm
  intro a j t hM ha hf hp hn
  have ht : Real.exp t ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (hf.inside.2.trans (Real.log_nonpos (Real.sqrt_nonneg _) ?_))
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using a.r.unit _ (min_le_right (j+1) a.r.k)⟩
  have hτ : Real.exp (-3*M) ≤ a.τ := hM ▸ record_micro ha
  let k := ⌈100*Real.log M⌉₊
  let I := {i : Fin (⌈3*M⌉₊+1) // k < i.val ∧ a.τ ≤ quarterTime t i.val}
  classical
  choose E he hE hQ using fun i : I => hb ht (hτ.trans i.2.2) i.2.1
    (hv hM ha hf hp hn i.1 i.2.2) (hw hM ha hf hp hn i.1 i.2.2)
  refine ⟨⋃ i, E i,MeasurableSet.iUnion he,?_,?_⟩
  · have hc : (Fintype.card I:ℝ) ≤ (⌈3*M⌉₊:ℝ)+1 := by
      exact_mod_cast (Fintype.card_le_of_injective Subtype.val
        (Subtype.val_injective : Function.Injective (fun i : I => i.val))).trans_eq
          (Fintype.card_fin _)
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => hE i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans (layer_sum Z hm)
  intro z hz n hτ' i hi hi'
  have hu : a.τ ≤ quarterTime t i := hτ' (i+1) hi
  have hu' : i ≤ ⌈3*M⌉₊ := by
    exact_mod_cast (age (hτ.trans hu) ht).1.trans (Nat.le_ceil _)
  let u : I := ⟨⟨i,Nat.lt_succ_of_le hu'⟩,hi',hu⟩
  exact hQ u z (fun he => hz (mem_iUnion.mpr ⟨u,he⟩))

end Critical.Shield.Spatial.Quartic
