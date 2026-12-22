import Critical.FixedTrackMeasured
import Critical.FixedTrackSafe
import Critical.TransitTangentSites

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedTrackNearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open Lens.FixedTrack



open Critical.Budget

private theorem still_reserve (hN : 100 ≤ N) (hn : N ≤ A) (hz : N ∈ Icc Z (2*Z))
    (hC : 1 ≤ C) (hα : 10*α ≤ tau Critical.Budget.a) :
    9*Real.exp (-A) ≤ (C/4)*Real.exp (-5*α*Z) := by
  have hZ : 0 ≤ Z := by linarith only [hN,hz.2]
  have h : 36 ≤ Real.exp (-5*α*Z- -A) := by
    unfold tau Critical.Budget.a at hα
    linarith only [hN,hn,hz.1,mul_le_mul_of_nonneg_right hα hZ,Real.add_one_le_exp (-5*α*Z- -A)]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h,mul_le_mul_of_nonneg_right hC (Real.exp_pos (-5*α*Z)).le]

/-- A common relative neighborhood for every late scale and every controlled
test. Only the centers require the derivative bound on the regular set. -/
theorem still_near (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hb : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N →
      ∀ {n : ℕ} {A C α : ℝ} {w : Input} {s : Gauge W φ m B A} {d : State},
        ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
        (∀ᶠ u in 𝓝 w, s.Room u) → 1 ≤ C → 10*α ≤ tau Critical.Budget.a →
        ‖direction d‖ ≤ Real.exp (8*A) →
        (∀ {Z : ℝ}, N ∈ Icc Z (2*Z) →
          ∀ (p : s.Shot (-Critical.Budget.a*Z)) (h : s.Room w),
            (ν₀).real (h.safe (s.grid.firstFace (-Critical.Budget.a*Z)))ᶜ ≤
              Real.exp (-(crudePrice m+2)*A) →
            ∀ f, Controlled Z f → |p.signedStill h (direction d) f| ≤ C/4 * Real.exp (-5*α*Z)) →
        ∀ᶠ u in 𝓝[stateBox n] w, StillTracks W φ m B J R N C α n u d := by
  obtain ⟨U,hlarge⟩ := eventually_atTop.mp (large_tests W φ m B hb)
  filter_upwards [rooms W φ m B J R,still_safe W φ m J R hb hc,
    eventually_ge_atTop (2*U),eventually_ge_atTop (100:ℝ)] with N hroom hsafe hU hN hh
  intro n A C α w s d h₀ he ha hw hC hα hv hp
  subst A
  have hn := le_max_left N (n:ℝ)
  have hm : max N (n:ℝ) ≤ 2*N :=
    h₀.2.bottom.trans (h₀.2.limit (f:=fun u => -u.1) (g:=fun _ => 2*N)
      (by fun_prop) continuousAt_const (fun h => h.top.trans h.short))
  have hs := ProbeAt.together (N:=N) hw (direction d)
    (fun k => hsafe hh h₀ he rfl hw k.window k.p hw.self_of_nhds)
  filter_upwards [hs.compare.filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr hw).filter_mono nhdsWithin_le_nhds] with u hu hwu
  intro Z L hz _ h₂ hsite
  refine ⟨hv,?_⟩
  intro g p' h' f hf
  have hA := max_le hsite.bottom (show (n:ℝ) ≤ -u.1 by linarith only [hsite.range.1.2])
  have hw' := hroom g he hn u hA hsite
  have hl := hlarge Z (by linarith only [hU,hz.2]) (max N (n:ℝ))
    ⟨hz.1.trans hn,by linarith only [hm,hz.2]⟩
  obtain ⟨hk,hy⟩ := s.test_index (hl s).charges
  let p : s.Shot (-Critical.Budget.a*Z) := ⟨hk,hy⟩
  let k : s.ProbeAt N := ⟨Z,hz,p,f,hf⟩
  have h := hw.self_of_nhds
  have hb₁ := hsafe hh h₀ he rfl hw hz p h
  have h₀' : ActiveCenter W φ m B J R N n u :=
    ⟨h₂,fun h => h.self_of_nhdsWithin hsite.range ⟨L,hsite⟩⟩
  have hb₂ := hsafe hh h₀' he rfl hw' hz p' h'
  have ht := hu k (p.measured_still h (hl s) hf hw hv hb₁)
    (p'.measured_still h' (hl g) hf hw' hv hb₂) (p.same_still p' hwu hw' _ _)
  have ht' := (abs_sub_abs_le_abs_sub (p'.signedStill h' (direction d) f)
    (p.signedStill h (direction d) f)).trans ((abs_sub_comm ..).le.trans ht)
  linarith only [ht',hp hz p h hb₁ f hf,still_reserve hN hn hz hC hα]

end Gauge
end Critical.Shield.Method.Vary
