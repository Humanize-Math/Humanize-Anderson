import PaperAlignment.DampedRun
import Critical.TransitEndTrack
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance dampedSafeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}


namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem detector_safe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hb : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N →
      ∀ {n : ℕ} {A : ℝ} {w : Input} {s : Gauge W φ m B A},
        ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
        (∀ᶠ u in 𝓝 w, s.Room u) → ∀ h : s.Room w,
          (ν₀).real (h.safe (s.grid.firstFace (-Critical.Budget.a*A)))ᶜ ≤
            Real.exp (-(crudePrice m+2)*A) := by
  obtain ⟨U,hlarge⟩ := eventually_atTop.mp (large_tests W φ m B hb)
  filter_upwards [still_safe W φ m J R hb hc,eventually_ge_atTop U,eventually_gt_atTop (0:ℝ)]
    with N hsafe hU hN hh
  intro n A w s hs he ha hw h
  have hn : N ≤ A := (le_max_left _ _).trans ha.ge
  have hm : A ≤ 2*N :=
    (ha.le.trans hs.2.bottom).trans (hs.2.limit (f:=fun u => -u.1) (g:=fun _ => 2*N)
      (by fun_prop) continuousAt_const (fun h => h.top.trans h.short))
  obtain ⟨hk,hy⟩ := s.test_index (hlarge N hU A ⟨hn,by linarith⟩ s).charges
  let p : s.Shot (-Critical.Budget.a*N) := ⟨hk,hy⟩
  have hu : -Critical.Budget.a*A ≤ -Critical.Budget.a*N := by
    unfold Critical.Budget.a
    linarith only [hn]
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans
    (hsafe hh hs he ha hw (show N ∈ Icc N (2*N) from ⟨le_rfl,by linarith⟩) p h)
  intro z hz h'
  apply hz
  rcases h' with h'|h'
  · exact Or.inl h'
  obtain ⟨l,hl,hh⟩ := Set.mem_iUnion₂.mp h'
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr
    ((Finset.mem_range.mp hl).trans_le (s.grid.first_le (hu.trans hy.2))),hh⟩)

end Gauge
end Critical.Shield.Method.Vary
