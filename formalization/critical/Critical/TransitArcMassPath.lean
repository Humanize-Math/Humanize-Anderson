import Critical.TransitArcMassCharge
import Critical.TransitFlatLocal
import Critical.TransitJointMeasure

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcMassPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}





variable {C κ : ℝ}

def ShortMass (g : Gauge W φ m B (scale j)) (D₀ R T κ C : ℝ) : Prop :=
  ∀ {w y : Record.Box}, Ends β D₀ j w y → Batch.FastClose κ j w y →
    ∀ {f : ℝ → ℝ}, (∃ H : ℝ≥0, LipschitzWith H f) →
      (∀ t ∈ Icc (0:ℝ) 1, f t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
        MeanPath.Interior (g.sample (curve j w y (t,f t))) P R 0) →
      massWeight (scale j) * |f 1 - f 0| ≤ C*naturalSize j w y

theorem short_mass_path {T' : ℝ} (hR : 0 < R) (hv : 2*R ≤ V) (ht : 0 < T)
    (ht' : T ≤ T') (hj : T' < J) (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T' (scale (j+1))) (hf : ∃ H : ℝ≥0, LipschitzWith H f)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, f t ∈ Ioo (low (scale (j+1)) T) (high (scale (j+1)) T) ∧
      MeanPath.Interior (g.sample (curve (j+1) w y (t,f t))) P R 0) :
    g.LevelPath J V T' w y (f 0) 0 f := by
  have hn := scale_pos (j+1)
  have hw : Link.width T (scale (j+1)) ≤ Link.width T' (scale (j+1)) := by
    unfold Link.width
    gcongr
  have hi (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
      f t ∈ Ioo (low (scale (j+1)) T') (high (scale (j+1)) T') :=
    ⟨lt_of_le_of_lt (sub_le_sub_left hw _) (hc _ h).1.1,
     lt_of_lt_of_le (hc _ h).1.2 (add_le_add_left hw _)⟩
  have hV : 0 < V := by linarith only [hv,hR]
  refine ⟨hf,rfl,by rw [abs_zero]; positivity,hi,?_,?_,?_⟩
  · intro t hu
    exact e.safe d (by linarith only [q.short]) (ht.trans_le ht') hj
      (t,f t) ⟨hu,Ioo_subset_Icc_self (hi t hu)⟩
  · intro t hu
    have hh := (hc t hu).2
    exact ⟨hh.trusted,hh.actual,fun i hi x hx => (hh.bound i hi x hx).trans_le
      (mul_le_mul_of_nonneg_right (by linarith only [hv,hR]) (Cutoff.variance_pos _).le)⟩
  intro t hu
  have hh := (hc t hu).2
  exact ⟨fun i hi x hx => (hh.bound i hi x hx).trans_le
    (mul_le_mul_of_nonneg_right (by linarith only [hv,hR]) (Cutoff.variance_pos _).le),
    by rw [← hh.actual,abs_zero]; positivity⟩

theorem mass_ends {a c : ℝ} (ha : 0 < a) (hf : ∃ H : ℝ≥0, LipschitzWith H f)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → a*|deriv f t| ≤ c) :
    a*|f 1 - f 0| ≤ c := by
  obtain ⟨K,hK⟩ := hf
  have hb : ∀ᵐ t : ℝ, t ∈ Ι (0:ℝ) 1 → ‖deriv f t‖ ≤ c/a := by
    have hn : ∀ᵐ t : ℝ, t ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hd,hn] with t hs ht h
    rw [uIoc_of_le zero_le_one] at h
    rw [Real.norm_eq_abs,le_div_iff₀ ha,mul_comm]
    exact hs ⟨h.1,h.2.lt_of_ne ht⟩
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae (f:=deriv f) hb
  rw [FixedMass.interval_integral_eq_sub_of_ae_deriv_lipschitz zero_le_one hK.continuous
    hK.lipschitzOnWith (hK.ae_differentiableAt_real.mono (fun _ h => h.hasDerivAt)),
    Real.norm_eq_abs,sub_zero,abs_one,mul_one,le_div_iff₀ ha,mul_comm] at hh
  exact hh

end Gauge
end Critical.Shield.Method.Vary
