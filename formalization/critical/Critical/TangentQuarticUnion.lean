import Critical.TangentQuarticLayer
import Critical.SpatialFourthActual
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticUnionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticUnionProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

def SmallFlags (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∀ {σ : ℝ}, 0 < σ → σ ≤ 1/100 → ∃ γ₁ : ℝ, 0 < γ₁ ∧
  ∀ o : Optic (Space Ω) β, o.γ ≤ γ₁ →
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∀ i, a.τ ≤ quarterTime t i → Visits W₀ φ a o M (stepRadius t i) (M^(-1/2+σ)) j

theorem layer_sum (Z : Depth) (hm : 512 ≤ M) :
    ((⌈3*M⌉₊:ℝ)+1)*Real.exp (-10*(Z.val*M)) ≤ Real.exp (-9*(Z.val*M)) := by
  have hh : (⌈3*M⌉₊:ℝ)+1 ≤ Real.exp (Z.val*M) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (le_mul_of_one_le_left
      (show 0 ≤ M by linarith) Z.property))
    rw [show M = M/2 + M/2 by ring,Real.exp_add]
    have hn := Nat.ceil_lt_add_one (by linarith : 0 ≤ 3*(M/2+M/2))
    nlinarith only [hn,hm,Real.add_one_le_exp (M/2)]
  exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq (by
    rw [←Real.exp_add]; congr 1; ring)

theorem SmallFlags.concentrated (h : SmallFlags W₀ φ m L B J K) (Z : Depth) :
    Concentrated Z W₀ φ m L B J K := by
  intro σ hσ hl
  obtain ⟨γ,hγ,hh⟩ := h hσ hl
  refine ⟨γ,hγ,?_⟩
  intro o ξ ho _
  refine ⟨100,by norm_num,?_⟩
  filter_upwards [hh o ho,one_layer W₀ φ m o hσ Z.val ξ,
    eventually_ge_atTop (512:ℝ)] with M hv hb hm
  intro a j t hM ha hf hp hn
  have ht : Real.exp t ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (hf.inside.2.trans (Real.log_nonpos (Real.sqrt_nonneg _) ?_))
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using a.r.unit _ (min_le_right (j+1) a.r.k)⟩
  have hτ : Real.exp (-3*M) ≤ a.τ := hM ▸ record_micro ha
  let k := ⌈100*Real.log M⌉₊
  let I := {i : Fin (⌈3*M⌉₊+1) // k < i.val ∧ a.τ ≤ quarterTime t i.val}
  classical
  choose E he hE hQ using fun i : I => hb ht (hτ.trans i.2.2) i.2.1
    (hv hM ha hf hp hn i.1 i.2.2)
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
