import Critical.OriginTouchRate

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchSummaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchSummaryTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.Method.Paths

set_option maxHeartbeats 620000 in
theorem summary {F₀ U₀ : ℝ} (hd : 0 < D) (hk : 0 < κ)
    (hc : 0 ≤ C) (hJ : 0 ≤ J) (hK : 0 < K) (hU : 0 ≤ U₀) (L₀ : ℝ) :
    ∀ᶠ A in atTop, ∀ {i : Cutoff} {y : Contact Ω δ} {γ c w N : ℝ}
      {j : ℕ} {T' : Ω → Tape (j+1)} {S : Tape j → Op} {H₁ : ℝ},
      1 ≤ i.length → 16416 ≤ Real.exp i.length →
      i.ε * (2*(φ.radius+3)) < 1 → i.ε * (2*(ψ.radius+3)) < 1 →
      1 ≤ A*γ^2 → 0 < γ → γ^2 ≤ 64/A → γ*Real.sqrt i.length ≤ 16 →
      1 ≤ y.S^2/i.ε^4 → y.S^2/i.ε^4 ≤ A^(1/8:ℝ) →
      1 ≤ N → A ≤ 2*N → w ≤ 1 →
      Joint φ ψ W i y γ c (amplitudeSq i y.S γ) V F₀ J →
      Frame y w (B*A) C κ → Rapid (y.a.shortGreen y.s) w U₀ κ →
      Measurable T' → SeparateTape P T' (D*w) →
      (∀ z, back (T' z) 0 = φ.sample W i.ε z) → (∀ z, front (T' z) 0 = ψ.sample W i.ε z) →
      Beam S w H₁ D κ → H₁ ≤ L₀*A^2 → (∀ z, S (back (T' z)) = liftOp y z) →
      Fee P w (N^(1/100:ℝ)*(amplitudeSq i y.S γ)^2/K)
        (pricePair φ W i y ψ γ c unitVector unitVector) := by
  filter_upwards [envelope φ W ψ,local_tail ψ W,
    distant_tail (tailCost B C U₀ δ) hk,
    read_distant (scalarCost L₀ U₀ J) D 10 hk,
    row_budget (pairCost δ V F₀ J) κ hK,eventually_ge_atTop (1:ℝ)] with
      A henv hrare htail hd₀ hrow hA
  intro i y γ c w N j T' S H₁ hi hi' hφ hψ hg hg' hg'' hg₀ ha hu hN ha' hw'
    hh hf hr ht hs hp hq h hx hX
  have hw := hf.lower
  have hv := hh.core.cost
  have hz := hh.side.cost
  have hδ := y.pos
  have hp₀ := zero_lt_one.trans_le hA
  have he : (y.S/i.ε^2)^2 ≤ A^(1/8:ℝ) := by
    rw [div_pow,← pow_mul];exact hu
  have h₀ : y.S/i.ε^2 ≤ A := by
    apply le_of_sq_le_sq _ hp₀.le
    exact he.trans ((Real.rpow_le_rpow_of_exponent_le hA
      (show (1/8:ℝ) ≤ ((2:ℕ):ℝ) by norm_num)).trans_eq (Real.rpow_natCast _ _))
  obtain ⟨Λ,hl,hY,hZ⟩ := henv hi hi' hφ hψ y.positive hg' hg₀ h₀
  have h₁ : Rare P (source ψ W i y.S γ) A w := by
    rw [hf.time] at he ⊢
    exact hrare hψ hw hg' hg'' he
  let E := amplitudeSq i y.S γ
  have heq : E = γ^2*(y.S^2/i.ε^4) := by unfold E amplitudeSq;ring
  have he' : 1 ≤ E*A := by
    rw [heq,mul_comm _ A,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hg ha
  have he₀ := pos_of_mul_pos_left (zero_lt_one.trans_le he') hp₀.le
  have hm := hh.core.mass.trans (mul_le_of_le_one_right hJ hh.core.small)
  have hu₀ := locality hl ht hp hq hY hZ h hX hf.time hU hk hr hh.core.norm hm
  have hc' := pair_one (J:=J) hδ hv hz
  obtain ⟨h₄,h₅⟩ := hd₀ hg ha hc' (scalar_growth hU hJ hA h.cost hx)
  rw [← heq] at h₅
  have hcost := htail (tail_nn hf.cost hc hU hδ) (tail_growth hU hA) he'
  have hn := zero_lt_one.trans_le hN
  have hrs : 0 ≤ scalarCost H₁ U₀ J*A^6 := mul_nonneg (scalar_nn h.cost hU hJ) (by positivity)
  exact board hu₀ hw hw' hd hrs hk (mul_nonneg (zero_le_one.trans hc') (sq_nonneg _))
    hs (fun hx hy => hh.pair hl hf hU hr hY hZ h₁ hcost he₀ hx hy)
    (cell_sum φ W i y ψ γ c) h₄ h₅ (by positivity) (hrow hN ha')
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

