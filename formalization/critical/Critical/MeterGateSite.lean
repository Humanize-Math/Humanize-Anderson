import Critical.MeterEarlyFace
import Critical.PivotTests
import Critical.TransitLensRules
import Critical.MeterRules

/-! The additional fixed-radius and law tests require no new centers.
A site on the extended mesh has an earlier site at the original rate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalGateSitesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x



open Trajectory (activeStrip stateBox velocities)
open Trajectory.Chart (moveCost)
variable {n : ℕ} {w : Input} {C α : ℝ}

theorem Site.earlier (h : Site W φ m.half B J R N L n w)
    (he : GateWindow W φ m B J R N) (hn : 10 ≤ β*N)
    (hg : Gain W φ m B J R A N r) (v : Gauge W φ m B (-w.1)) :
    Site W φ m B J R N (2*N) n w := by
  obtain ⟨g,j,hj⟩ := h.gauge
  have hx : Trajectory.Body.Safe β J (-w.1) w.2.1 :=
    ⟨hj.valid.toInside,hj.valid.bound,by linarith only [hj.valid.clock,q.beta],hj.valid.small⟩
  have hi := hg.inward v h.bottom hx
  obtain ⟨U,hu⟩ := he.inward h.bottom hj.valid g
  have hl := h.top.trans h.short
  obtain ⟨i,hi'⟩ := v.face hx he.short hl
    (mul_le_mul_of_nonneg_left h.bottom (by norm_num))
  have ht : 10 ≤ -(β/2)*L - -β*(2*N) := by
    linarith only [hn,mul_le_mul_of_nonneg_left h.short q.beta.le]
  have hc := (v.mate g w.2.1).through_early hi hu (Half.steps (v.valid hx).origin) hj.cap hj.face ht
  exact ⟨h.range,h.bottom,hl,le_rfl,h.close,v,i,hx,hc,hi'⟩

def SharedSites (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) :=
  ∀ {w : Input} {n : ℕ} {L : ℝ}, Site W φ m.half B J R N L n w →
    Site W φ m B J R N (2*N) n w

theorem shared_sites (hw : ∀ᶠ N in atTop, GateWindow W φ m B J R N)
    (hG : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hg : ∀ᶠ N in atTop, Gain W φ m B J R A N r) :
    ∀ᶠ N in atTop, SharedSites W φ m B J R N := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp hG
  filter_upwards [hw,hg,eventually_ge_atTop T,eventually_ge_atTop (10/β)] with N he h hh hn
  intro w n L hs
  obtain ⟨v⟩ := ht _ (hh.trans hs.bottom)
  exact hs.earlier he ((div_le_iff₀' q.beta).mp hn) h v

theorem SharedSites.outside (he : SharedSites W φ m B J R N)
    (hw : ¬ActiveCenter W φ m B J R N n w)
    (hr : ∀ u, (¬ (N < (n:ℝ)+1 ∧ ∃ L, Site W φ m B J R N L n u)) →
      (0:State) ∈ (r.tests N n).good u) :
    ∀ᶠ u in 𝓝[stateBox n] w, (0:State) ∈
      ((observe W φ m.half B J R (observeTests W φ m B J R C α r)).tests N n).good u := by
  have hv : ∀ᶠ u in 𝓝[stateBox n] w, ¬ (N < (n:ℝ)+1 ∧ ∃ L, Site W φ m B J R N L n u) := by
    by_cases hn : N < (n:ℝ)+1
    · have h' : ¬NearSite W φ m B J R N n w := fun hu => hw ⟨hn,hu⟩
      exact (not_frequently.mp h').mono fun _ h h₀ => h h₀.2
    exact .of_forall fun _ h => hn h.1
  filter_upwards [hv] with u hu
  refine views_good.mpr ⟨tests_good.mpr ⟨hr _ hu,?_⟩,?_⟩
  · intro Z L hZ hL hn hs
    exact (hu ⟨hn,L,hs⟩).elim
  intro L A g hh ha _ hs
  have ht := Nat.lt_floor_add_one A
  rw [hh] at ht
  exact (hu ⟨ha.trans_lt ht,2*N,he hs⟩).elim

end Critical.Shield.Method.Vary
