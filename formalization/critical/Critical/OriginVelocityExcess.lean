import Critical.OriginVelocitySquared

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovExcessInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovExcessTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}


namespace Room
open Outer.Modulation Shot RollingNoise.Six
variable (h : s.Room w)


theorem price_envelope (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    ∃ Y : (ℕ → Ω) → ℝ, Measurable Y ∧ (∀ z, 0 ≤ Y z) ∧
      Paid (Seed.product P) Y (Real.exp (-800*A)) ∧
      ∀ᵐ z ∂ν₀, h.weightAt lengthMove z ^ 2 ≤ 4*(U/h.data.i.ε^2)^2 + Y z := by
  obtain ⟨d⟩ := jet_split φ
  obtain ⟨D,hD,h₀⟩ := jet_second W φ d.up m B J
  obtain ⟨F,hF,h₁⟩ := jet_second W φ d.down m B J
  have ha := d.positive
  have hb := d.positive'
  refine ⟨d.a*D+d.b*F,by positivity,?_⟩
  filter_upwards [h₀,h₁,eventually_ge_atTop (4*d.a^2+4*d.b^2)] with N hu hv hn
  intro A θ s w h hw p
  let Y (ψ : UnitTorusMollifier) (D : ℝ) := tailField ψ (Seed.copy W 0) h.data.i h.data.g D
  have hm (ψ : UnitTorusMollifier) (D : ℝ) : Measurable (Y ψ D) := by
    have hh := (ψ.measurable_sample (Seed.copy W 0) h.data.i.ε).norm.const_mul h.data.g
    exact Measurable.ite (measurableSet_le hh measurable_const) measurable_const hh
  have hi : Real.exp (-(A+2)) < h.data.i.ε := by
    rw [data,record_scale,Real.exp_lt_exp]
    linarith only [(Plate.limits hw s.pos.le).2]
  refine ⟨fun z => 4*d.a^2*Y d.up D z^2+4*d.b^2*Y d.down F z^2,
    ((hm d.up D).pow_const 2 |>.const_mul _).add ((hm d.down F).pow_const 2 |>.const_mul _),
    fun _ => by positivity,?_,h.velocity_charge d hi hD hF⟩
  refine (((hu h hw p).mul (by positivity : 0 ≤ 4*d.a^2)).add
    ((hv h hw p).mul (by positivity : 0 ≤ 4*d.b^2))).raise ?_
  rw [← add_mul]
  have hh := (hn.trans p.low).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [s.pos]

theorem price_split (hE : MeasurableSet E) (he : (ν₀).real Eᶜ ≤ Real.exp (-100*A))
    (hA : 1 ≤ A)
    (hu : 0 ≤ K) (hk : σ^2*(4*K+2) ≤ allowance β A)
    {Y : (ℕ → Ω) → ℝ} (hm : Measurable Y) (hn : ∀ z, 0 ≤ Y z)
    (hp : Paid (Seed.product P) Y (Real.exp (-800*A)))
    (hw : ∀ᵐ z ∂ν₀, h.weightAt lengthMove z ^ 2 ≤ 4*K^2 + Y z) :
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ S ⊆ E ∧ (ν₀).real Sᶜ ≤ Real.exp (-64*A) ∧
      (∀ᵐ z ∂(ν₀).restrict S, σ^2*h.weightAt lengthMove z ≤ allowance β A) ∧
      Paid (Seed.product P) (Sᶜ.indicator (fun z => (E.indicator (h.weightAt lengthMove) z)^2))
        (2*Real.exp (-800*A)) := by
  let F := {z | 4*K^2 + 1 < Y z}
  have hf : MeasurableSet F := measurableSet_lt measurable_const hm
  let S := E ∩ Fᶜ
  have hs : MeasurableSet S := hE.inter hf.compl
  refine ⟨S,hs,inter_subset_left,?_,?_,?_⟩
  · have hh : (ν₀).real F ≤ Real.exp (-800*A) := by
      have hh : Paid (Seed.product P) (F.indicator (fun _ => 1)) (Real.exp (-800*A)) := by
        refine hp.mono (.of_forall fun z => ?_)
        by_cases hz : z ∈ F
        · rw [indicator_of_mem hz,abs_one,abs_of_nonneg (hn z)]
          exact (le_add_of_nonneg_left (by positivity : 0 ≤ 4*K^2)).trans (le_of_lt hz)
        · rw [indicator_of_not_mem hz,abs_zero]
          exact abs_nonneg _
      have ht := hh.integral
      rwa [integral_indicator hf,setIntegral_const,smul_eq_mul,mul_one,
        abs_of_nonneg measureReal_nonneg] at ht
    rw [show Sᶜ = Eᶜ ∪ F by unfold S;rw [compl_inter,compl_compl]]
    refine (measureReal_union_le _ _).trans ((add_le_add he hh).trans ?_)
    have hl := Real.exp_le_exp.mpr (by linarith only [hA] : -800*A ≤ -100*A)
    have h₀ : 2 ≤ Real.exp (36*A) := (show 2 ≤ 36*A+1 by linarith only [hA]).trans
      (Real.add_one_le_exp _)
    refine (add_le_add le_rfl hl).trans ?_
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add];congr 1;ring)
  · filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hw] with z hz hz'
    have hh : Y z ≤ 4*K^2 + 1 := not_lt.mp hz.2
    exact (mul_le_mul_of_nonneg_left (le_of_sq_le_sq
      (by nlinarith only [hz',hh,hu,sq_nonneg K]) (by positivity : 0 ≤ 4*K+2)) (sq_nonneg _)).trans hk
  · refine (hp.mul (by norm_num : (0:ℝ) ≤ 2)).mono ?_
    filter_upwards [hw] with z hz
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (hn z))]
    by_cases h₀ : z ∈ Sᶜ
    · rw [indicator_of_mem h₀,abs_of_nonneg (sq_nonneg _)]
      by_cases h₁ : z ∈ E
      · rw [indicator_of_mem h₁]
        have h₂ : 4*K^2+1 < Y z := not_not.mp fun h₂ => h₀ ⟨h₁,h₂⟩
        linarith only [hz,h₂]
      rw [indicator_of_not_mem h₁]
      rw [show (0:ℝ)^2=0 by norm_num]
      exact mul_nonneg (by norm_num) (hn z)
    rw [indicator_of_not_mem h₀,abs_zero]
    exact mul_nonneg (by norm_num) (hn z)

end Room
end Gauge
end Critical.Shield.Method.Vary

