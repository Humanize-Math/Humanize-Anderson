import Critical.TransitMidRead
import Critical.TransitMidSquare
import Critical.MeterLoss

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMidRaysInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem mid_sq_average {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {F G : Y → ℝ} (hf : Integrable F μ) (hg : Integrable G μ)
    (hi : Integrable (fun y => (F y-G y)^2) μ) :
    ((∫ y, F y ∂μ) - ∫ y, G y ∂μ)^2 ≤ ∫ y, (F y-G y)^2 ∂μ := by
  let c := ∫ y, F y - G y ∂μ
  have hh : ∀ y, 2*c*(F y-G y) - c^2 ≤ (F y-G y)^2 := fun y => by
    nlinarith only [sq_nonneg (F y-G y-c)]
  have he := integral_mono (((hf.sub hg).const_mul (2*c)).sub (integrable_const (c^2))) hi hh
  have hfg : Integrable (fun y => F y - G y) μ := hf.sub hg
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hfg.const_mul (2*c)) (integrable_const (c^2)),
    integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at he
  rw [← integral_sub hf hg]
  exact le_trans (show c^2 ≤ 2*c*c-c^2 by linarith) he

include p in
theorem near_mid (h : s.MidSetup X Z) {f : Fourier → ℝ} (hf : Controlled A f)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) :
    NearLip (s.still Z f) w := by
  obtain ⟨R,hr,hr',he⟩ := scale_window hw.self_of_nhds
  let L := X^23*Real.exp (historyExponent m*A)
  have hL : 0 < L := by have := h.account.pos; unfold L; positivity
  refine ⟨L,hL,{u | s.Room u ∧ ∀ g : s.Room u, RollingNoise.Box.Fits R g.indexScale}, hw.and he,?_⟩
  intro u hu v hv
  obtain ⟨hi,hh⟩ := mid_square h p hu.1 hv.1 hf hr hr' (hu.2 hu.1) (hv.2 hv.1)
  have ha := mid_sq_average (p.integrable_still _ hf u) (p.integrable_still _ hf v) hi
  rw [p.mid_average hf hu.1,p.mid_average hf hv.1,Real.dist_eq]
  apply le_of_sq_le_sq _ (mul_nonneg hL.le dist_nonneg)
  rw [sq_abs]
  exact (ha.trans hh).trans_eq (by unfold L; ring)

private theorem mid_price {X Y n : ℝ} (h : X ≤ Real.exp (-(Y+2)*n))
    {D : ℝ} (hd : D ≤ Real.exp (Y*n)) :
    X*Real.exp ((Y+1)*n) + (2*Real.exp (Y*n) + 2*D)/Real.exp ((Y+1)*n) ≤
      5*Real.exp (-n) := by
  refine (add_le_add (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))) (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add,show -(Y+2)*n+(Y+1)*n = -n by ring,
    ← add_mul, mul_div_assoc,← Real.exp_sub,show Y*n-(Y+1)*n = -n by ring]
  ring


theorem mid_ray (h : s.MidSetup X Z) {f : Fourier → ℝ} (hf : Controlled A f)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hbad : (ν₀).real (hw.self_of_nhds.safe (s.grid.firstFace (-Critical.Budget.a*Z)))ᶜ ≤
      Real.exp (-(crudePrice m+2)*A))
    (hcost : |p.signedStill hw.self_of_nhds v f| + 5*Real.exp (-A) ≤ V) :
    LocalRay (s.still Z f) w v V := by
  let j := s.grid.firstFace (-Critical.Budget.a*Z)
  let h₀ := hw.self_of_nhds
  let E := h₀.safe j
  let D := h₀.jet v s.surface j
  let L := p.stillJet (Lens.dampRate Z) f h₀ v D
  have he : MeasurableSet E := h₀.safe_meas p.bound
  have hg : ∀ᵐ z ∂(ν₀).restrict E, h₀.good j z := by
    filter_upwards [ae_restrict_mem he] with z hz
    exact h₀.safe_good hz
  have hd := path_differential v hw s.surface_coupled p.bound hg
  have hr := p.regular_still (σ := Lens.dampRate Z) (Real.exp_pos _) hf hw hd
  have hq := mid_secants h p hf hw hv le_rfl
  obtain ⟨g,hi,hz,hs,hl,hf',hu⟩ := hq.signed he hr
  let b : Shift ν₀ (p.stillObserved (Lens.dampRate Z) f) w v :=
    ⟨E,he,L,hr,g,hi,hz,hs,hf'⟩
  have ht := Real.exp_pos ((crudePrice m+1)*A)
  exact b.local_ray hq ht ((add_le_add hu (mid_price hbad hl)).trans hcost)
    (hw.mono fun _ hr => p.mid_average hf hr)

end Shot
end Gauge
end Critical.Shield.Method.Vary
