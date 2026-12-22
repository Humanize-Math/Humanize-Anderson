import Critical.OriginTouchThree

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchUnifiedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchUnifiedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
theorem unified {F₀ U₀ : ℝ} (hd : 0 < D) (hk : 0 < κ)
    (hv : 0 ≤ V) (hz : 0 ≤ F₀) (hc : 0 ≤ C) (hJ : 0 ≤ J) (hK : 0 < K) (hU : 0 ≤ U₀) (L₀ : ℝ) :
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
        (pricePair φ W i y ψ γ c unitVector unitVector) ∧
      Fee P w (N^(1/100:ℝ)*(amplitudeSq i y.S γ)/K)
        (massPair φ W i y γ unitVector unitVector) ∧
      Fee P w (N^(1/100:ℝ)*Real.sqrt (amplitudeSq i y.S γ)/K)
        (target φ W i y ψ γ c unitVector unitVector) := by
  let L₁ := scalarCost L₀ U₀ 0
  let L₂ := scalarCost L₀ U₀ J
  filter_upwards [envelope φ W ψ,summary (δ:=δ) (B:=B) (V:=V) (F₀:=F₀)
      φ W ψ hd hk hc hJ hK hU L₀,
    fees (P:=P) hd hk L₁ hK (mass_one (δ:=δ) (J:=J) hv),
    fees (P:=P) hd hk (L₂+L₂) hK (trial_one (J:=J) hv hz),eventually_ge_atTop (1:ℝ)] with
      A henv hp₀ hm₀ ht₀ hA
  intro i y γ c w N j T' S H₁ hi hi' hφ hψ hg hg' hg'' hg₀ ha hu hN ha' hw'
    hh hf hr ht hs hp hq h hx hX
  refine ⟨hp₀ hi hi' hφ hψ hg hg' hg'' hg₀ ha hu hN ha' hw' hh hf hr ht hs hp hq h hx hX,?_⟩
  have hw := hf.lower
  have hp₁ := zero_lt_one.trans_le hA
  have h₀ : y.S/i.ε^2 ≤ A := by
    apply le_of_sq_le_sq _ hp₁.le
    rw [div_pow,← pow_mul]
    exact hu.trans ((Real.rpow_le_rpow_of_exponent_le hA
      (show (1/8:ℝ) ≤ ((2:ℕ):ℝ) by norm_num)).trans_eq (Real.rpow_natCast _ _))
  obtain ⟨Λ,hl,hY,hZ⟩ := henv hi hi' hφ hψ y.positive hg' hg₀ h₀
  let E := amplitudeSq i y.S γ
  have heq : E = γ^2*(y.S^2/i.ε^4) := by unfold E amplitudeSq;ring
  have he' : 1 ≤ A*E := by
    rw [heq,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hg ha
  have he₀ := pos_of_mul_pos_right (zero_lt_one.trans_le he') hp₁.le
  have hm := hh.core.mass.trans (mul_le_of_le_one_right hJ hh.core.small)
  have he₂ : E^2 ≤ E := pow_le_of_le_one he₀.le hh.core.small (by decide)
  have he₃ : E ≤ Real.sqrt E := (Real.le_sqrt he₀.le he₀.le).mpr he₂
  constructor
  · have hm₁ := mass_locality hl ht hp hY h hX hf.time hU hk hr hh.core.norm
    have hu₁ : massLocal H₁ U₀*A^6 ≤ L₁*A^10 :=
      (mul_le_mul_of_nonneg_right (mass_local_le h.cost hU) (by positivity)).trans
        (scalar_growth hU (J:=0) le_rfl hA h.cost hx)
    exact hm₀ he' he₂ (mul_nonneg (mass_local_nn h.cost hU) (by positivity)) hu₁
      hN ha' hw hw' hs hm₁ (fun hf' hg' => mass_rms hh.core hf.time he₀ hf' hg')
      (mass_sum φ W i y γ)
  · have ht₁ := target_locality hl ht hp hq hY hZ h hX hf.time hU hk hr hh.core.norm hm
    have he₁ := scalar_growth hU hJ hA h.cost hx
    have hb := h.cost
    have h₁ := scalar_nn hb hU hJ
    have hx' := ((mul_le_mul_of_nonneg_right (first_le (B:=H₁) hU hJ)
      (by positivity : 0 ≤ A^6)).trans he₁)
    exact ht₀ he' (he₂.trans he₃) (by positivity)
      ((add_le_add hx' he₁).trans_eq (add_mul L₂ L₂ (A^10)).symm) hN ha' hw hw' hs ht₁
      (fun hf' hg' => trial_cell hh hf.time (Real.sqrt_pos.mpr he₀) (Real.sq_sqrt he₀.le).symm hf' hg')
      (target_sum φ ψ W i y γ c)
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

