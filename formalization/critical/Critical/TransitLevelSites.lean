import Critical.TransitLevelSpeeds
import Critical.ScoreBoundary
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelInteriorSitesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem interior_site (s : Gauge W φ m B N) (hn : 1 ≤ N)
    (hx : Trajectory.Body.Safe β J N x) (hi : Interior (s.sample x) P R u) :
    Site W φ m B J R N N ⌊N⌋₊ (-N,x,x) := by
  have hl := Nat.floor_le s.pos.le
  have hu := (Nat.lt_floor_add_one N).le
  have hs := hx.toInside.size hn hu
  refine ⟨⟨⟨by change _ ≤ -N; linarith only [hu],neg_le_neg hl⟩,hs,hs⟩,
    (neg_neg N).ge,(neg_neg N).le,by linarith only [hn],?_,?_⟩
  · rw [dist_self]; positivity
  change ∃ v : Gauge W φ m B (- -N), ∃ i, CheckAt v x J R (-β*N) i
  rw [neg_neg]
  refine ⟨s,(s.sample x).r.k,hx,fun i hi' z hz _ => (hi.bound i hi' z hz).le,le_rfl,?_⟩
  rw [(s.sample x).r.last_arc,mem_singleton_iff]
  exact (final_radius (s.sample x)).symm

theorem interior_rooms (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) :
    ∀ᶠ N in atTop, ∀ (s : Gauge W φ m B N) {x : State} {u : ℝ},
      Trajectory.Body.Safe β J N x → Interior (s.sample x) P R u →
      ∀ᶠ z in 𝓝 (-N,x,(0:State)), s.Room z := by
  filter_upwards [rooms W φ m B J R,eventually_ge_atTop (1:ℝ)] with N h hN
  intro s x u hx hi
  have he := h s rfl le_rfl _ (neg_neg N).ge (s.interior_site hN hx hi)
  have hc : ContinuousAt (fun z : Input => (z.1,z.2.1,z.2.1)) (-N,x,0) := by fun_prop
  filter_upwards [hc.eventually he] with z hz
  exact ⟨hz.lo,hz.hi,hz.inside,hz.principal,hz.clip⟩

theorem interior_exclusion {H y₀ : ℝ} (hc : Core W φ m B J H N) (hr : R ≤ H)
    (s : Gauge W φ m B N) (hx : Trajectory.Body.Safe β J N x)
    (hi : Interior (s.sample x) P R u) (p : s.Shot y₀) (hy : y₀ ≤ -β*N)
    (h : s.Room (-N,x,0)) : h.Exclusion (s.grid.firstFace y₀) (crudePrice m) := by
  have hh (t : ℝ) (ht : t = - -N) (g : Gauge W φ m B t) (ha : N ≤ t) (he : ⌊t⌋₊ = ⌊N⌋₊)
      (hs : Trajectory.Body.Safe β J t x) (h₁ : y₀ ≤ -β*t)
      (h₂ : Through (g.sample x) P y₀ H) :
      h.Exclusion (s.grid.firstFace y₀) (crudePrice m) := by
    subst t
    exact hc s le_rfl h g ha he hs p h₁ h₂
  refine hh N (neg_neg N).symm s le_rfl rfl hx hy ?_
  intro i hi' z hz _
  exact (hi.bound i hi' z hz).le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by norm_num)) (s.sample x).i.variance_pos.le)

end Gauge
end Critical.Shield.Method.Vary
