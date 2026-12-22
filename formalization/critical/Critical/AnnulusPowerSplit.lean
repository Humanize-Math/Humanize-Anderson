import Critical.AnnulusPowerTotal

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {r b J K L T : ℝ}

theorem split16 {F : Field} {p q : UnitTorus → ℝ}
    {U V E : UnitTorus → ℝ} (hE : Continuous E)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : 0 < s) (hm : Integrable q ν)
    (hu : ∀ x, U x ^ 16 ≤ C/s^4*weighted a x f 16)
    (hp : ∀ x, p x^16 ≤ q x)
    (hz : ∀ y, (∫ x, q x * window a x y) ≤ K*s^4)
    (hb : 0 ≤ b) (hr : 0 < r)
    (hv : ∀ x, V x ^ 16 ≤ C/r^4*weighted b x g 16)
    (hw : ∀ y, (∫ x, window b y x) ≤ T*r^4)
    (h₁ : ∀ x, ‖F x‖ ≤ L*p x*U x+E x ∨ ‖F x‖ ≤ J*V x+E x) :
    mass16 F ≤ 65536*sixteen E^16 +
      (65536*L^16*C*K*mass16 f + 65536*J^16*C*T*mass16 g) := by
  let c := 65536*L^16*(C/s^4)
  let d := 65536*J^16*(C/r^4)
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hf := (weighted_fubini16 hm ha f).1
  have hh (x : UnitTorus) : ‖F x‖^16 ≤ 65536*E x^16 +
      (c*(q x * weighted a x f 16) + d*weighted b x g 16) := by
    have hq : 0 ≤ q x := (show 0 ≤ p x ^ 16 by positivity).trans (hp x)
    rcases h₁ x with h|h
    · have h' := (pow_le_pow_left₀ (norm_nonneg _) h 16).trans (sum_sixteenth _ _)
      have hd' := mul_le_mul (hp x) (hu x) (by positivity) hq
      have hh := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 65536*L^16)
      unfold c
      linarith only [h',hh,mul_nonneg hd (weighted_nn b x g 16)]
    · have h' := (pow_le_pow_left₀ (norm_nonneg _) h 16).trans (sum_sixteenth _ _)
      have hh := mul_le_mul_of_nonneg_left (hv x) (by positivity : 0 ≤ 65536*J^16)
      unfold d
      linarith only [h',hh,mul_nonneg hc (mul_nonneg hq (weighted_nn a x f 16))]
  have hi : Integrable (fun x => 65536*E x^16) ν := ci (by fun_prop)
  have hj : Integrable (fun x => weighted b x g 16) ν := ci (weighted_cts16 b g)
  have h := integral_mono (ci (by fun_prop)) (hi.add ((hf.const_mul c).add (hj.const_mul d))) hh
  change mass16 F ≤ ∫ x, 65536*E x^16 + (c*(q x * weighted a x f 16) + d*weighted b x g 16) at h
  have hfg : Integrable (fun x => c*(q x * weighted a x f 16) + d*weighted b x g 16) ν :=
    (hf.const_mul c).add (hj.const_mul d)
  rw [integral_add hi hfg,integral_add (hf.const_mul c)
    (hj.const_mul d),integral_const_mul,integral_const_mul,integral_const_mul] at h
  rw [sixteen_pow hE]
  refine h.trans (add_le_add le_rfl (add_le_add ?_ ?_))
  · refine (mul_le_mul_of_nonneg_left (weighted_le16 hm ha f hz) hc).trans_eq ?_
    unfold c
    field_simp
    ring
  · refine (mul_le_mul_of_nonneg_left (weighted_integral_bound16 hb g hw) hd).trans_eq ?_
    unfold d
    field_simp
    ring

end Critical.Shield.Spatial.Quartic
