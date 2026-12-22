import Critical.TransitTangentSquare
import Critical.MeterLoss

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentSignedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent
namespace Shot
variable {X V : ℝ} (p : s.Shot (-Critical.Budget.a*Z))

def signedTest (h : s.Room w) (v : Input) (f : Fourier → ℝ) :=
  ∫ z in h.safe (s.grid.firstFace (-Critical.Budget.a*Z)),
    p.responseJet (Lens.dampRate Z) f h v
      (h.jet v s.surface (s.grid.firstFace (-Critical.Budget.a*Z))) z ∂ν₀

private theorem lens_price {X Y n : ℝ} (h : X ≤ Real.exp (-(Y+2)*n))
    {D : ℝ} (hd : D ≤ Real.exp (Y*n)) :
    X*Real.exp ((Y+1)*n) + (2*Real.exp (Y*n) + 2*D)/Real.exp ((Y+1)*n) ≤
      5*Real.exp (-n) := by
  refine (add_le_add (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))) (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add,show -(Y+2)*n+(Y+1)*n = -n by ring,
    ← add_mul, mul_div_assoc,← Real.exp_sub,show Y*n-(Y+1)*n = -n by ring]
  ring


theorem signed_ray (h : s.Large X Z) {f : Fourier → ℝ} (hf : Controlled Z f)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hbad : (ν₀).real (hw.self_of_nhds.safe (s.grid.firstFace (-Critical.Budget.a*Z)))ᶜ ≤
      Real.exp (-(crudePrice m+2)*A))
    (hcost : |p.signedTest hw.self_of_nhds v f| + 5*Real.exp (-A) ≤ V) :
    LocalRay (s.test Z f) w v V := by
  let j := s.grid.firstFace (-Critical.Budget.a*Z)
  let h₀ := hw.self_of_nhds
  let E := h₀.safe j
  let D := h₀.jet v s.surface j
  let L := p.responseJet (Lens.dampRate Z) f h₀ v D
  have he : MeasurableSet E := h₀.safe_meas p.bound
  have hg : ∀ᵐ z ∂(ν₀).restrict E, h₀.good j z := by
    filter_upwards [ae_restrict_mem he] with z hz
    exact h₀.safe_good hz
  have hd := path_differential v hw s.surface_coupled p.bound hg
  have hr := p.regular_test (σ := Lens.dampRate Z) (Real.exp_pos _) hf hw hd
  have hq := test_secants h p hf hw hv le_rfl
  obtain ⟨g,hi,hz,hs,hl,hf',hu⟩ := hq.signed he hr
  let b : Shift ν₀ (p.lensObserved (Lens.dampRate Z) f) w v :=
    ⟨E,he,L,hr,g,hi,hz,hs,hf'⟩
  have ht := Real.exp_pos ((crudePrice m+1)*A)
  exact b.local_ray hq ht ((add_le_add hu (lens_price hbad hl)).trans hcost)
    (hw.mono fun _ hr => p.average_test hf hr)

end Shot
end Gauge
end Critical.Shield.Method.Vary
