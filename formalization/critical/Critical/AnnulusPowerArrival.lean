import Critical.AnnulusPowerLimit

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highArrivalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}




def Mass16 (u : UV) (D : ℝ) :=
  Integrable (fun x => ‖u x‖^16) ν ∧ (∫ x, ‖u x‖^16) ≤ D

theorem Mass16.mono {u : UV} {D T : ℝ} (h : Mass16 u D) (he : D ≤ T) : Mass16 u T :=
  ⟨h.1,h.2.trans he⟩

theorem arrive16 (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hl : loss q (ticks a) ≤ 1/2) (hu : ‖v.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hs : a.τ ≤ stage t i) (hs' : width t i^2 ≤ 64*a.τ) :
    Mass16 v ((mill16 o q K C)^16 * (Real.exp t^4 + mass16 (reads hG v t i))) :=
  fatou16 (U:=fun n => reads hG v t (i+n)) (lights16 hG v t i)
    (by have := mass16_nn (reads hG v t i); positivity) (march16 o h v b hl hu hv hs hs')

theorem arrival16 (o : Optic (Space Ω) β) (q : Plan β) (C K : ℝ)
    {χ : ℝ} (hχ : 0 < χ) :
    ∀ᶠ M : ℝ in atTop, ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {j i : ℕ} {t : ℝ} {G : KineticMatrix}
      {hG : matrixCube G (1/8)} {z : Space Ω},
      Channel a W₀ j (Real.exp t) M hG → ∀ v : UnitTorusDomain, Bare a z K →
      loss q (ticks a) ≤ 1/2 →
      ‖v.val‖ ≤ C*Real.exp t^2 → ‖(a.pre j).A z v‖ ≤ C →
      a.τ ≤ stage t i → width t i^2 ≤ 64*a.τ →
      mass16 (reads hG v t i) ≤ M^(χ/2)*(Real.exp t)^4 →
      Mass16 v (M^χ*(Real.exp t)^4) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (half_pos hχ)).eventually
      (eventually_ge_atTop (2*mill16 o q K C ^16))] with M hm hk
  intro m a j i t G hG z h v b hl hu hv hs hs' hf
  have hp := zero_lt_one.trans_le hm
  have hw := Real.one_le_rpow hm (half_pos hχ).le
  refine (arrive16 o h v b hl hu hv hs hs').mono ?_
  calc
    _ ≤ mill16 o q K C ^16 * (M^(χ/2)*(Real.exp t)^4 + M^(χ/2)*(Real.exp t)^4) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (by positivity) hw) hf)
        (by positivity)
    _ = (2*mill16 o q K C ^16)*M^(χ/2)*(Real.exp t)^4 := by ring
    _ ≤ M^(χ/2)*M^(χ/2)*(Real.exp t)^4 := by gcongr
    _ = _ := by rw [← Real.rpow_add hp,add_halves]

end Critical.Shield.Spatial.Quartic
