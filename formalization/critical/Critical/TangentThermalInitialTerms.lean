import Critical.TangentThermalPaired

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovThermalInitialTermsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovThermalInitialTermsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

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
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus}



open scoped ComplexConjugate
open Room

open Shot Outer
namespace Optic
variable (p : s.Optic y j) (h : s.Room w)
local notation "c₀" => p.contact h
local notation "k₀" => j

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}


local notation "Bloc" => Tangent.Match.Velocity MatrixData
variable {x X : Bloc} {p h} {t H : ℝ}

theorem rebase (r : p.PaidBlock h σ (X.1,X.2.1*(σ^2/ρ^2),X.2.2) K)
    (hs : 0 < σ) : p.PaidBlock h ρ X K := by
  refine (show Start.Paired _ _ _ _ _ from r).congr (.of_forall fun z => ?_)
  rw [forwardMap,forwardMap,LinearMap.comp_apply,LinearMap.comp_apply]
  apply congrArg
  have he : X.2.1*(σ^2/ρ^2)/σ^2 = X.2.1/ρ^2 := by
    rw [← mul_div_assoc,div_right_comm,mul_div_cancel_right₀ _ (by positivity)]
  simp only [forward,LinearMap.coe_mk,AddHom.coe_mk,he]

theorem opening_fields {Z : ℝ} (hz : 0 ≤ Z)
    (ha : |a| ≤ Z) (hb : |b/g| ≤ Z) (hg : 0 < g) 
    (hH : Readings.size Z x ≤ H)
    (hX : X = Tangent.Match.trial a b g x) :
    |X.1| *Z ≤ H ∧ |X.2.1| ≤ H ∧ |X.2.2.1/g| ≤ H ∧ ‖X.2.2.2‖ ≤ H := by
  have hx := mul_nonneg (abs_nonneg x.1) hz
  have hu := abs_nonneg x.2.1
  have hv := abs_nonneg x.2.2.1
  have hw := norm_nonneg x.2.2.2
  rw [Readings.size,Tangent.expense,abs_of_nonneg hw] at hH
  subst X
  change |x.1| *Z ≤ H ∧ |x.1*a+x.2.1| ≤ H ∧ |(x.1*b+g*x.2.2.1)/g| ≤ H ∧ ‖x.2.2.2‖ ≤ H
  refine ⟨by linarith,?_,?_,by linarith⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [hH,mul_le_mul_of_nonneg_left ha (abs_nonneg x.1),hv,hw]
  rw [add_div,mul_div_cancel_left₀ _ hg.ne',mul_div_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [hH,mul_le_mul_of_nonneg_left hb (abs_nonneg x.1),hu,hw]


theorem Flight.composite (r : p.Flight h d₀ C R σ (t/2)) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hs : 0 < σ) (hρ : 0 < ρ) (hr : σ ≤ τ*ρ) (hτ : 1 ≤ τ)
    (ha : |a| ≤ h.data.g/t^2) (hb : |b/h.data.g| ≤ h.data.g/t^2)
    (hH : Readings.size (h.data.g/t^2) x ≤ H)
    (hX : X = Tangent.Match.trial a b h.data.g x) :
    p.PaidBlock h ρ X (7*blockPrice R*τ^2*H) := by
  have hg := h.data.g_positive
  have ht : 0 < t := by linarith only [r.unit]
  obtain ⟨hl,hm,hq,hu⟩ := opening_fields (by positivity) ha hb hg hH hX
  have he : ((X.1,X.2.1*(σ^2/ρ^2),X.2.2):Bloc) =
      X.1 • ((1,0,0,0):Bloc) + (X.2.1*(σ^2/ρ^2)) • ((0,1,0,0):Bloc)
        + (X.2.2.1/h.data.g) • ((0,0,h.data.g,0):Bloc) +
            ((0,0,0,X.2.2.2):Bloc) := by
    ext <;> simp [Prod.smul_mk,div_mul_cancel₀ _ hg.ne']
  refine rebase ?_ hs
  rw [he]
  refine (((((r.clock hw).scale _).add ((r.mass hw).scale _)).add
    ((r.variance hw).scale _)).add (r.tensor hw _)).less ?_
  have hR := zero_le_one.trans r.trial.regular.big
  obtain ⟨hB,-,h₁,h₂,h₃⟩ := block_price hR
  have h₄ : 1 ≤ τ^2 := one_le_pow₀ hτ
  have h₅ : 0 ≤ H := (abs_nonneg _).trans hm
  have h₆ : blockPrice R*H ≤ blockPrice R*τ^2*H :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le h₄) h₅
  have h₇ : |X.1| *(bill R*(h.data.g/(t/2)^2)) ≤ 4*(blockPrice R*H) := by
    rw [show |X.1| *(bill R*(h.data.g/(t/2)^2)) = 4*(bill R*(|X.1| *(h.data.g/t^2))) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₂ hl (by positivity) hB.le) (by norm_num)
  have h₈ : |X.2.1*(σ^2/ρ^2)| *lump R ≤ blockPrice R*τ^2*H := by
    have hh : σ^2/ρ^2 ≤ τ^2 := by
      rw [div_le_iff₀ (by positivity),←mul_pow]
      exact pow_le_pow_left₀ hs.le hr 2
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ σ^2/ρ^2)]
    exact (mul_le_mul (mul_le_mul hm hh (by positivity) h₅) h₁ (lump_pos R).le
      (by positivity)).trans_eq (by ring)
  have h₉ : |X.2.2.1/h.data.g| * bill R ≤ blockPrice R*H :=
    (mul_le_mul hq h₂ (bill_pos hR).le h₅).trans_eq (mul_comm _ _)
  have h₀ := mul_le_mul h₃ hu (norm_nonneg _) hB.le
  linarith only [h₆,h₇,h₈,h₉,h₀]

end Optic
end Gauge
end Critical.Shield.Method.Vary

