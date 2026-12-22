import Critical.TransitMomentSite
import Critical.TransitWideBound

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentStubsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
open Trajectory (direction LocalRay Rules stateBox)

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {f n : ℕ} {R M c : ℝ} {v : State} {r : Rules}

/-- Only the earlier response blocks are tested, including on the two
additional grids. No endpoint kernel moment is required. -/
def Stubs (s : Gauge W φ m B A) (w : Input) (v : State)
    (N J R : ℝ) (n f : ℕ) (b : ℕ → ℕ) : Prop :=
  s.EarlyMean w v N R f (b 0) ∧ s.EarlyHeat w v N R f (b 0) ∧
  (NearSite W φ m.half B J R A n w → ∀ g : Gauge W φ m.half B A,
    (∀ᶠ u in 𝓝 w, g.Room u) → g.EarlyMean w v A R f (b 1)) ∧
  (NearSite W φ m.half.half B J R A n w → ∀ g : Gauge W φ m.half.half B A,
    (∀ᶠ u in 𝓝 w, g.Room u) → g.EarlyMean w v A R f (b 2))

structure SightData (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop where
  covered : Covered W φ m B J R N
  rooms : ∀ {n : ℕ} {w : Input}, NearSite W φ m B J R N n w →
    ∀ s : Gauge W φ m B (max N (n:ℝ)), ∀ᶠ u in 𝓝 w, s.Room u

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sight_data (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hj : 0 < J) (hc : ∀ᶠ M in atTop, Covered W φ m B J R M) :
    ∀ᶠ M in atTop, SightData W φ m B J R M := by
  have hg := hc.mono fun M hM => hM.grids M le_rfl
  filter_upwards [hc,NearSite.rooms W φ m B J hg hj] with M h h'
  exact ⟨h,fun hn => h' hn⟩

theorem EarlyMean.shorter {l : ℕ} (h : s.EarlyMean w v M R f l) (hn : N ≤ M) :
    s.EarlyMean w v N R f l :=
  fun L hL => h L ⟨hL.1,hL.2.trans (mul_le_mul_of_nonneg_left hn (by norm_num))⟩

theorem ReadControl.wide {l : ℕ} (ht : ReadControl W φ m B J R A f l)
    (hv : ‖direction v‖ ≤ Real.exp (8*A)) (hk : ‖kinetic v‖ ≤ A^2) (hN : 0 < N)
    (hr : r.c ≤ β/60) (hc : SightData W φ m B J R A)
    (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ))
    (he : NearSite W φ m B J R A n w → ∀ s : Gauge W φ m B A,
      (∀ᶠ u in 𝓝 w, s.Room u) → s.EarlyMean w v A R f l) :
    ∀ᶠ u in 𝓝[stateBox n] w, WideDirections W φ m B J R N (cost r N) n u v := by
  have hM : N ≤ A := (le_max_left _ _).trans ha.ge
  have he' : A = max A (n:ℝ) := (max_eq_left ((le_max_right _ _).trans ha.ge)).symm
  have hh : NearSite W φ m B J R A n w → ∃ s : Gauge W φ m B A,
      (∀ᶠ u in 𝓝 w, s.Room u) ∧ s.EarlyMean w v A R f l := by
    intro hs
    obtain ⟨g⟩ := hc.covered.grids _ le_rfl
    have hrm := hc.rooms hs
    rw [← he'] at hrm
    exact ⟨g,hrm g,he hs g (hrm g)⟩
  filter_upwards [ht.early_views hv hk hN (hN.trans_le hM) hM hr hc.covered hn he' hh] with u hu
  intro L T g hi hg hz _ _ hs
  rw [← ha] at hs
  exact hu g hi (ha.le.trans (max_le hg (hi ▸ Nat.floor_le g.pos.le))) hz hs

end Gauge
end Critical.Shield.Method.Vary
